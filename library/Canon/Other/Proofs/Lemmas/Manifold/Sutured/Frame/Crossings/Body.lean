import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ChildFrame
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Side
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Screen

/-!
# The body of a frame beside screening arcs

Some of the arcs in which a sheet meets the discs screen the cores. The body is what still reaches
a core with these arcs taken away. Each screening arc is beside the body, and so has a far side in
its disc, with pieces of index adding up to the crossings there and the new ones at the ends of the
arc, less two. If no piece of the body has a pocket, what is left bounds the crossings of the
squares of a child by the crossings of the body and the new ones at the ends of the arcs on its
side.

## Main results

* `Canon.Sutured.Frame.IsTransversal.eventually_collarIndex_le_bodyIndex`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N}

variable {F : Frame O P} {φ : N → ℂ} {D T : Set N}

/-- A preconnected set lies in a closed set that it meets and in which it is open. -/
private theorem subset_of_eventually {X : Type*} [TopologicalSpace X] {A S : Set X}
    (hA : IsPreconnected A) (hS : IsClosed S) (h : ∀ x ∈ A ∩ S, ∀ᶠ y in 𝓝 x, y ∈ A → y ∈ S)
    (hne : (A ∩ S).Nonempty) : A ⊆ S := by
  intro a ha
  by_contra haS
  obtain ⟨x, hx⟩ := hne
  have hint : ∀ z ∈ A ∩ S, z ∈ interior (S ∪ Aᶜ) := fun z hz =>
    mem_interior_iff_mem_nhds.2 ((h z hz).mono fun w hw => (em (w ∈ A)).imp hw id)
  obtain ⟨z, hzA, hzu, hzv⟩ := hA _ Sᶜ isOpen_interior hS.isOpen_compl
    (fun z hz => (em (z ∈ S)).imp (fun h' => hint z ⟨hz, h'⟩) id) ⟨x, hx.1, hint x hx⟩ ⟨a, ha, haS⟩
  exact (interior_subset hzu).elim hzv fun h' => h' hzA

/-- The sizes of disjoint parts of a finite set add up to at most its size. -/
private theorem sum_ncard_le {X ι : Type*} {t : Finset ι} {f : ι → Set X} {S : Set X}
    (hS : S.Finite) (hsub : ∀ i ∈ t, f i ⊆ S) (h : (t : Set ι).PairwiseDisjoint f) :
    ∑ i ∈ t, (f i).ncard ≤ S.ncard := by
  rw [← finsum_mem_coe_finset, ← t.finite_toSet.ncard_biUnion (fun i hi => hS.subset (hsub i hi)) h]
  exact ncard_le_ncard (iUnion₂_subset hsub) hS

/-- The components of a part of a disc are those of that part of the discs. -/
private theorem connectedComponentIn_inter_disc (hD : D ∈ F.discs) {X : Set N} {x : N}
    (hx : x ∈ D ∩ X) :
    connectedComponentIn (D ∩ X) x = connectedComponentIn (discSet P F.core F.disc ∩ X) x := by
  refine (connectedComponentIn_mono x (inter_subset_inter_left _ (F.subset_discSet hD))).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨F.subset_discSet hD hx.1, hx.2⟩)
      fun y hy => ⟨?_, (connectedComponentIn_subset _ _ hy).2⟩)
  rw [← F.eq_of_mem_discs hD hx.1]
  exact connectedComponentIn_mono x inter_subset_left hy

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

omit [T2Space N] in
/-- A component of a disc off a closed set is closed there. -/
private theorem mem_component_of_mem_closure (hD : D ∈ F.discs) {A : Set N} (hA : IsClosed A)
    {y w : N} (hw : w ∈ D \ A) (hwy : w ∈ closure (connectedComponentIn (D \ A) y)) :
    w ∈ connectedComponentIn (D \ A) y := by
  obtain ⟨z, hz, hiff⟩ := ((mem_closure_iff_frequently.1 hwy).and_eventually
    (eventually_mem_component_iff hD hA (y := y) hw)).exists
  exact (hiff (connectedComponentIn_subset _ _ hz).1).1 hz

omit [T2Space N] in
/-- A component of a disc off a closed set that meets it comes up to that set. -/
private theorem exists_mem_closure_component (hD : D ∈ F.discs) {A : Set N} (hA : IsClosed A)
    (hne : (D ∩ A).Nonempty) : ∀ y ∈ D \ A,
      ∃ q ∈ D ∩ A, q ∈ closure (connectedComponentIn (D \ A) y) := by
  obtain ⟨q, hq⟩ := hne
  intro y hy
  by_contra! hno
  refine hno q hq (subset_of_eventually (F.isPreconnected_of_mem_discs hD) isClosed_closure
    (fun x hx => ?_) ⟨y, hy.1, subset_closure (mem_connectedComponentIn hy)⟩ hq.1)
  have hxA : x ∈ D \ A := ⟨hx.1, fun h => hno x ⟨hx.1, h⟩ hx.2⟩
  filter_upwards [eventually_mem_component_iff hD hA (y := y) hxA] with z hz hzD
  exact subset_closure ((hz hzD).2 (mem_component_of_mem_closure hD hA hxA hx.2))

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The arcs of the sheet at the points of the screen lie in it. -/
private theorem component_subset_screen (hD : D ∈ F.discs)
    (hT : T ⊆ discSet P F.core F.disc ∩ φ ⁻¹' {1}) (hTc : IsClosed T)
    (harcs : ∀ x ∈ T, ∀ᶠ y in 𝓝 x, y ∈ discSet P F.core F.disc → φ y = 1 → y ∈ T) :
    ∀ a ∈ D ∩ T, connectedComponentIn (D ∩ φ ⁻¹' {1}) a ⊆ D ∩ T := fun a ha _ hz =>
  ⟨(connectedComponentIn_subset _ _ hz).1, subset_of_eventually
    isPreconnected_connectedComponentIn hTc (fun x hx => (harcs x hx.2).mono fun _ hy hyA =>
      hy (F.subset_discSet hD (connectedComponentIn_subset _ _ hyA).1)
        (connectedComponentIn_subset _ _ hyA).2)
    ⟨a, mem_connectedComponentIn (show a ∈ D ∩ φ ⁻¹' {1} from ⟨ha.1, (hT ha.2).2⟩), ha.2⟩ hz⟩

variable (hφ : P.IsSheet φ) (hF : F.IsTransversal φ) (hD : D ∈ F.discs)
  (hT : T ⊆ discSet P F.core F.disc ∩ φ ⁻¹' {1}) (hTc : IsClosed T)
  (harcs : ∀ x ∈ T, ∀ᶠ y in 𝓝 x, y ∈ discSet P F.core F.disc → φ y = 1 → y ∈ T)
include hφ hF hD hT hTc harcs

/-- Each of the screening arcs in a disc has a far side, and these and the body make up the disc
off the arcs. -/
private theorem exists_far_sides {b : N} (hb : b ∈ D \ T)
    (hvis : ∀ x ∈ D ∩ T, x ∈ closure (connectedComponentIn (D \ T) b)) :
    let Z := D ∩ φ ⁻¹' {1}
    let B := connectedComponentIn (D \ T) b
    let 𝒜 := connectedComponentIn Z '' (D ∩ T)
    ∃ g : Set N → N,
      (∀ A ∈ 𝒜, g A ∈ D \ A ∧ Disjoint B (connectedComponentIn (D \ A) (g A))) ∧
      𝒜.PairwiseDisjoint (fun A => connectedComponentIn (D \ A) (g A)) ∧
      D \ T ⊆ B ∪ ⋃ A ∈ 𝒜, connectedComponentIn (D \ A) (g A) ∧
      ∀ A ∈ 𝒜, ∀ r ∈ A ∩ P.edge,
        (∃ᶠ z in 𝓝 r, z ∈ B ∧ 0 < P.sign r * (φ z).im) ∨
          ∃ᶠ z in 𝓝 r, z ∈ connectedComponentIn (D \ A) (g A) ∧ 0 < P.sign r * (φ z).im := by
  intro Z B 𝒜
  have : Nonempty N := ⟨b⟩
  have hDs := F.subset_discSet hD
  have hDc : IsClosed D := (F.isCompact_of_mem_discs hD).isClosed
  have hD' := F.isPreconnected_of_mem_discs hD
  have htr := fun x hx => hF.transverse x (hDs hx)
  have hedge := fun x hx => hF.transverse_edge x (hDs hx)
  have hB : B ⊆ D \ T := connectedComponentIn_subset _ _
  have hTZ : D ∩ T ⊆ Z := fun x hx => ⟨hx.1, (hT hx.2).2⟩
  have harcT := component_subset_screen hD hT hTc harcs
  have hAc : ∀ a ∈ D ∩ T, IsClosed (connectedComponentIn Z a) := fun a ha => by
    rw [connectedComponentIn_eq_image (hTZ ha)]
    exact (hDc.inter (isClosed_singleton.preimage hφ.contMDiff.continuous)
      ).isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  -- the two sides at a point of `T`
  have hsides : ∀ p ∈ D ∩ T, ∃ S : ℝ → Set N, ∀ s : ℝ, s ≠ 0 →
      IsPreconnected (S s) ∧ S s ⊆ D \ T ∧ (∀ᶠ q in 𝓝 p, q ∈ D ∩ T → q ∈ closure (S s)) ∧
        ∀ᶠ z in 𝓝 p, z ∈ D → 0 < s * (φ z).im → z ∈ S s := by
    intro p hp
    have h := fun s (hs : s ≠ 0) =>
      exists_preconnected_side F hφ hD hF.off_cores htr hedge hp.1 (hTZ hp).2 hs
    choose! S hS hSsub hSev _ using h
    refine ⟨S, fun s hs => ⟨hS s hs, fun z hz => ⟨(hSsub s hs hz).1, fun h => ?_⟩, ?_, hSev s hs⟩⟩
    · simpa [show φ z = 1 from (hT h).2] using (hSsub s hs hz).2
    · filter_upwards [(hSev s hs).eventually_nhds] with q hq hqT
      obtain ⟨-, -, -, -, hfr⟩ :=
        exists_preconnected_side F hφ hD hF.off_cores htr hedge hqT.1 (hTZ hqT).2 hs
      exact mem_closure_iff_frequently.2 ((hfr.and_eventually hq).mono fun z hz =>
        hz.2 hz.1.1 hz.1.2)
  choose! S hS hSsub hScl hSev using hsides
  -- a component at a point holds one of its sides
  have hadj : ∀ p ∈ D ∩ T, ∀ y, p ∈ closure (connectedComponentIn (D \ T) y) →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ S p s ⊆ connectedComponentIn (D \ T) y := by
    intro p hp y hpy
    have hre : ∀ᶠ z in 𝓝 p, 0 < (φ z).re := continuousAt_const.eventually_lt
      (Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt
      (by simp [show φ p = 1 from (hTZ hp).2])
    obtain ⟨z, hz, hzre, hzT, hz1, hz2⟩ := ((mem_closure_iff_frequently.1 hpy).and_eventually
      (hre.and ((harcs p hp.2).and ((hSev p hp 1 one_ne_zero).and
        (hSev p hp (-1) (by norm_num)))))).exists
    obtain ⟨hzD, hzT'⟩ := connectedComponentIn_subset _ _ hz
    have hpos : ∀ s : ℝ, s ≠ 0 → z ∈ S p s → S p s ⊆ connectedComponentIn (D \ T) y :=
      fun s hs hzS => by
        rw [connectedComponentIn_eq hz]
        exact (hS p hp s hs).subset_connectedComponentIn hzS (hSsub p hp s hs)
    rcases lt_trichotomy (φ z).im 0 with h | h | h
    · exact ⟨-1, .inr rfl, hpos _ (by norm_num) (hz2 hzD (by linarith))⟩
    · exact absurd (hzT (hDs hzD) (hφ.eq_one_of_im_eq_zero (hDs hzD).1.1 h hzre.le)) hzT'
    · exact ⟨1, .inl rfl, hpos _ one_ne_zero (hz1 hzD (by linarith))⟩
  -- so it is at each point of the arc
  have hwhole : ∀ p ∈ D ∩ T, ∀ y, p ∈ closure (connectedComponentIn (D \ T) y) →
      connectedComponentIn Z p ⊆ closure (connectedComponentIn (D \ T) y) := by
    intro p hp y hpy
    refine subset_of_eventually isPreconnected_connectedComponentIn isClosed_closure
      (fun x hx => ?_) ⟨p, mem_connectedComponentIn (hTZ hp), hpy⟩
    have hxT := harcT p hp hx.1
    obtain ⟨s, hs, hsub⟩ := hadj x hxT y hx.2
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    filter_upwards [hScl x hxT s hs0] with q hq hqA
    exact closure_mono hsub (hq (harcT p hp hqA))
  -- of three components at a point two are equal
  have hshare : ∀ p ∈ D ∩ T, ∀ s : ℝ, s ≠ 0 → ∀ y y', S p s ⊆ connectedComponentIn (D \ T) y →
      S p s ⊆ connectedComponentIn (D \ T) y' →
      connectedComponentIn (D \ T) y = connectedComponentIn (D \ T) y' := by
    intro p hp s hs y y' h h'
    obtain ⟨w, hw⟩ : (S p s).Nonempty :=
      closure_nonempty_iff.1 ⟨p, (hScl p hp s hs).self_of_nhds hp⟩
    exact (connectedComponentIn_eq (h hw)).trans (connectedComponentIn_eq (h' hw)).symm
  have htwo : ∀ p ∈ D ∩ T, ∀ y y', p ∈ closure (connectedComponentIn (D \ T) y) →
      p ∈ closure (connectedComponentIn (D \ T) y') → connectedComponentIn (D \ T) y ≠ B →
      connectedComponentIn (D \ T) y' ≠ B →
      connectedComponentIn (D \ T) y = connectedComponentIn (D \ T) y' := by
    intro p hp y y' hy hy' hne hne'
    obtain ⟨s, hs, hsy⟩ := hadj p hp y hy
    obtain ⟨s', hs', hsy'⟩ := hadj p hp y' hy'
    obtain ⟨t, ht, htb⟩ := hadj p hp b (hvis p hp)
    have h0 : ∀ u : ℝ, u = 1 ∨ u = -1 → u ≠ 0 := fun u hu => by
      rcases hu with rfl | rfl <;> norm_num
    have hts : t ≠ s := fun e => hne (hshare p hp t (h0 t ht) _ _ (e ▸ hsy) htb)
    have hts' : t ≠ s' := fun e => hne' (hshare p hp t (h0 t ht) _ _ (e ▸ hsy') htb)
    obtain rfl : s = s' := by
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> rcases ht with rfl | rfl <;>
        simp_all
    exact hshare p hp s (h0 s hs) _ _ hsy hsy'
  -- an arc separates, and beyond it there is no other
  have hfar : ∀ A ∈ 𝒜, ∃ y ∈ D \ A,
      connectedComponentIn (D \ A) y = connectedComponentIn (D \ T) y ∧
        connectedComponentIn (D \ T) y ≠ B ∧ A ⊆ closure (connectedComponentIn (D \ T) y) := by
    rintro _ ⟨a, ha, rfl⟩
    set A := connectedComponentIn Z a
    have hAT := harcT a ha
    have hbA : b ∈ D \ A := ⟨hb.1, fun h => hb.2 (hAT h).2⟩
    obtain ⟨y, hy, hby⟩ : ∃ y ∈ D \ A, b ∉ connectedComponentIn (D \ A) y := by
      by_contra! hall
      obtain ⟨δ, ⟨hfin, hcard⟩, ⟨-, hside⟩, hδ⟩ :=
        ((eventually_ncard_pieces F hφ hD hF.off_cores htr hedge).and
          ((eventually_ncard_pieces_side F hφ hD hF.off_cores htr hedge (hTZ ha) hbA).and
            self_mem_nhdsWithin)).exists
      replace hδ : 0 < δ := hδ
      have hfull : {E ∈ connectedComponentIn (D ∩ {z | 0 ≤ P.cutHeight φ δ z}) ''
          (D ∩ {z | 0 ≤ P.cutHeight φ δ z}) | E ⊆ connectedComponentIn (D \ A) b} =
          connectedComponentIn (D ∩ {z | 0 ≤ P.cutHeight φ δ z}) ''
            (D ∩ {z | 0 ≤ P.cutHeight φ δ z}) := by
        refine sep_eq_self_iff_mem_true.2 ?_
        rintro _ ⟨x, -, rfl⟩ z hz
        obtain ⟨hzD, hz0⟩ := connectedComponentIn_subset _ _ hz
        have hzA : z ∈ D \ A := ⟨hzD, fun h => by
          simp [Piece.cutHeight, Piece.cutGauge,
            show φ z = 1 from (connectedComponentIn_subset _ _ h).2] at hz0
          linarith⟩
        rw [← connectedComponentIn_eq (hall z hzA)]
        exact mem_connectedComponentIn hzA
      rw [hfull, hcard, add_left_inj] at hside
      have hlt : {C ∈ connectedComponentIn Z '' Z | C ⊆ connectedComponentIn (D \ A) b} ⊂
          connectedComponentIn Z '' Z := by
        refine (ssubset_iff_of_subset fun C hC => hC.1).2
          ⟨A, mem_image_of_mem _ (hTZ ha), fun h => ?_⟩
        exact (connectedComponentIn_subset (D \ A) b
          (h.2 (mem_connectedComponentIn (hTZ ha)))).2 (mem_connectedComponentIn (hTZ ha))
      exact (ncard_lt_ncard hlt (finite_arcs F hφ hD hF.off_cores htr hedge)).ne hside.symm
    have hYT : connectedComponentIn (D \ A) y ⊆ D \ T := fun q hq => by
      refine ⟨(connectedComponentIn_subset _ _ hq).1, fun hqT => hby ?_⟩
      obtain ⟨hqD, hqA⟩ := connectedComponentIn_subset _ _ hq
      obtain ⟨z, hzB, hiff⟩ := ((mem_closure_iff_frequently.1 (hvis q ⟨hqD, hqT⟩)).and_eventually
        (eventually_mem_component_iff hD (hAc a ha) (y := y) ⟨hqD, hqA⟩)).exists
      have hzY := (hiff (hB hzB).1).2 hq
      rw [connectedComponentIn_eq hzY]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hzB
        (fun w hw => show w ∈ D \ A from ⟨(hB hw).1, fun h => (hB hw).2 (hAT h).2⟩)
        (mem_connectedComponentIn hb)
    have heq : connectedComponentIn (D \ A) y = connectedComponentIn (D \ T) y :=
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hy) hYT).antisymm
        (connectedComponentIn_mono y (sdiff_subset_sdiff_right fun z hz => (hAT hz).2))
    refine ⟨y, hy, heq, fun h => hby ?_, ?_⟩
    · rw [heq, h]
      exact mem_connectedComponentIn hb
    obtain ⟨q, hq, hqc⟩ := exists_mem_closure_component hD (hAc a ha)
      ⟨a, ha.1, mem_connectedComponentIn (hTZ ha)⟩ y hy
    have hAq : connectedComponentIn Z q = A := (connectedComponentIn_eq hq.2).symm
    exact hAq ▸ hwhole q (hAT hq.2) y (heq ▸ hqc)
  choose! g hg hgeq hgne hgA using hfar
  refine ⟨g, fun A hA => ⟨hg A hA, disjoint_left.2 fun z hzB hzY => ?_⟩, ?_, ?_, ?_⟩
  · rw [hgeq A hA] at hzY
    exact hgne A hA ((connectedComponentIn_eq hzY).trans (connectedComponentIn_eq hzB).symm)
  · intro A hA A' hA' hne
    refine disjoint_left.2 fun z hz hz' => hne ?_
    simp only at hz hz'
    obtain ⟨a, ha, rfl⟩ := id hA
    obtain ⟨a', ha', rfl⟩ := id hA'
    have he : connectedComponentIn (D \ T) (g (connectedComponentIn Z a')) =
        connectedComponentIn (D \ connectedComponentIn Z a) (g (connectedComponentIn Z a)) := by
      rw [hgeq _ hA] at hz ⊢
      rw [hgeq _ hA'] at hz'
      exact (connectedComponentIn_eq hz').trans (connectedComponentIn_eq hz).symm
    have hcl := hgA _ hA' (mem_connectedComponentIn (hTZ ha'))
    rw [he] at hcl
    by_contra hne'
    have hmem := mem_component_of_mem_closure hD (hAc a ha)
      ⟨ha'.1, fun h => hne' (connectedComponentIn_eq h)⟩ hcl
    rw [hgeq _ hA] at hmem
    exact (connectedComponentIn_subset _ _ hmem).2 ha'.2
  · intro x hx
    by_cases hxB : connectedComponentIn (D \ T) x = B
    · exact .inl (hxB ▸ mem_connectedComponentIn hx)
    rcases (D ∩ T).eq_empty_or_nonempty with he | hne
    · have hDT : D ⊆ D \ T := fun z hz => ⟨hz, fun h => he.subset ⟨hz, h⟩⟩
      exact .inl (hD'.subset_connectedComponentIn hb.1 hDT hx.1)
    obtain ⟨q, hq, hqc⟩ := exists_mem_closure_component hD hTc hne x hx
    have hA : connectedComponentIn Z q ∈ 𝒜 := mem_image_of_mem _ hq
    refine .inr (mem_biUnion hA ?_)
    rw [hgeq _ hA, htwo q hq _ x (hgA _ hA (mem_connectedComponentIn (hTZ hq))) hqc (hgne _ hA) hxB]
    exact mem_connectedComponentIn hx
  · rintro _ ⟨a, ha, rfl⟩ r ⟨hr, hr0⟩
    have hA : connectedComponentIn Z a ∈ 𝒜 := mem_image_of_mem _ ha
    have hrT := harcT a ha hr
    have hs : P.sign r ≠ 0 := fun h =>
      hF.off_sutures r (hDs hrT.1) ⟨hr0, h⟩ (hTZ hrT).2
    obtain ⟨U, hU, hUsub, hUev, hUfr⟩ :=
      exists_preconnected_side F hφ hD hF.off_cores htr hedge hrT.1 (hTZ hrT).2 hs
    have hUT : U ⊆ D \ T := fun z hz => ⟨(hUsub hz).1, fun h => by
      simpa [show φ z = 1 from (hT h).2] using (hUsub hz).2⟩
    have hfr : ∃ᶠ z in 𝓝 r, z ∈ U ∧ 0 < P.sign r * (φ z).im :=
      (hUfr.and_eventually hUev).mono fun z hz => ⟨hz.2 hz.1.1 hz.1.2, hz.1.2⟩
    obtain ⟨w, hw, -⟩ := hfr.exists
    have hUK : U ⊆ connectedComponentIn (D \ T) w :=
      hU.subset_connectedComponentIn hw hUT
    by_cases hwB : connectedComponentIn (D \ T) w = B
    · exact .inl (hfr.mono fun z hz => ⟨hwB ▸ hUK hz.1, hz.2⟩)
    · have hrc : r ∈ closure (connectedComponentIn (D \ T) w) :=
        closure_mono hUK (mem_closure_iff_frequently.2 (hfr.mono fun z hz => hz.1))
      refine .inr (hfr.mono fun z hz => ⟨?_, hz.2⟩)
      rw [hgeq _ hA, htwo r hrT _ w (hgA _ hA hr) hrc (hgne _ hA) hwB]
      exact hUK hz.1

/-- The piece that reaches the cores of a square crosses the new sutures at most as often as the
body of the square meets the sutures and the favourable ends on it. -/
private theorem eventually_ncard_square_piece_le [SigmaCompactSpace N]
    (hvis : ∀ x ∈ T, x ∈ closure (F.body T))
    (hbody : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y},
      x ∈ F.body T → (∀ i, Disjoint (connectedComponentIn
        (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x) {y | F.core i y = 0}) →
      2 ≤ (connectedComponentIn (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x ∩
        {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}).ncard)
    {b : N} {i : Fin F.card} (hbD : b ∈ D) (hbi : F.core i b = 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ D ∩ {z | 0 ≤ P.cutHeight φ δ z},
      (connectedComponentIn (D ∩ {z | 0 ≤ P.cutHeight φ δ z}) x ∩
        {z | ∃ i, F.core i z = 0}).Nonempty →
      (connectedComponentIn (D ∩ {z | 0 ≤ P.cutHeight φ δ z}) x ∩
        {z | P.cutHeight φ δ z = 0 ∧ P.cutSign φ z = 0}).ncard ≤
      (F.body T ∩ P.sutures ∩ D).ncard +
        ({r ∈ T ∩ P.edge | ∃ᶠ z in 𝓝 r, z ∈ F.body T ∧ 0 < P.sign r * (φ z).im} ∩ D).ncard := by
  classical
  have hDs := F.subset_discSet hD
  have htr := fun x hx => hF.transverse x (hDs hx)
  have hedge := fun x hx => hF.transverse_edge x (hDs hx)
  have hcorner : ∀ x ∈ D ∩ P.sutures, φ x ≠ 1 := fun x hx => hF.off_sutures x (hDs hx.1) hx.2
  set W := {z | ∃ i, F.core i z = 0}
  set Z := D ∩ φ ⁻¹' {1}
  set B := connectedComponentIn (D \ T) b
  set R := {r ∈ T ∩ P.edge | ∃ᶠ z in 𝓝 r, z ∈ F.body T ∧ 0 < P.sign r * (φ z).im}
  have hTZ : D ∩ T ⊆ Z := fun z hz => ⟨hz.1, (hT hz.2).2⟩
  have hWT : ∀ z ∈ D ∩ W, z ∉ T := fun z ⟨hz, j, hj⟩ h =>
    hF.off_cores j z (hDs hz).1.1 hj.ge (hT h).2
  have hbot : IsPreconnected (D ∩ W) := by
    have h := F.isPreconnected_bottom b (hDs hbD)
    rwa [F.eq_of_mem_discs hD hbD] at h
  have hWB : D ∩ W ⊆ B := hbot.subset_connectedComponentIn ⟨hbD, i, hbi⟩
    fun z hz => show z ∈ D \ T from ⟨hz.1, hWT z hz⟩
  have hb : b ∈ D \ T := ⟨hbD, hWT b ⟨hbD, i, hbi⟩⟩
  have hcomp : ∀ z ∈ D \ T, connectedComponentIn (D \ T) z =
      connectedComponentIn (discSet P F.core F.disc \ T) z := fun z hz => by
    simpa only [sdiff_eq] using connectedComponentIn_inter_disc hD (X := Tᶜ) hz
  have hBbody : B ⊆ F.body T := fun z hz => by
    have hzD := connectedComponentIn_subset _ _ hz
    refine ⟨⟨hDs hzD.1, hzD.2⟩, i, b, ?_, hbi⟩
    rw [← hcomp z hzD, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hb
  have hbodyB : ∀ z ∈ F.body T, z ∈ D → z ∈ B := by
    rintro z ⟨⟨-, hzT⟩, j, w, hw, hj⟩ hzD
    rw [← hcomp z ⟨hzD, hzT⟩] at hw
    have hwB := hWB ⟨(connectedComponentIn_subset _ _ hw).1, j, hj⟩
    rw [show B = connectedComponentIn (D \ T) z from
      (connectedComponentIn_eq hwB).trans (connectedComponentIn_eq hw).symm]
    exact mem_connectedComponentIn ⟨hzD, hzT⟩
  have hvisB : ∀ x ∈ D ∩ T, x ∈ closure B := fun x hx => mem_closure_iff_frequently.2 <|
    ((mem_closure_iff_frequently.1 (hvis x hx.2)).and_eventually
      (F.eventually_mem_of_mem_discs hD hx.1)).mono fun z hz =>
        hbodyB z hz.1 (hz.2 hz.1.1.1)
  obtain ⟨g, hg, hgd, hcover, hends⟩ := exists_far_sides hφ hF hD hT hTc harcs hb hvisB
  have harcfin : (connectedComponentIn Z '' (D ∩ T)).Finite :=
    (finite_arcs F hφ hD hF.off_cores htr hedge).subset (image_mono hTZ)
  set 𝒜 := harcfin.toFinset
  set Y := fun A => connectedComponentIn (D \ A) (g A)
  set RY := fun A : Set N =>
    {r ∈ A ∩ P.edge | ∃ᶠ z in 𝓝 r, z ∈ Y A ∧ 0 < P.sign r * (φ z).im}
  have hTfin := finite_sutures_union_rim F hφ hD hF.off_cores hcorner hedge
  have hRfin : (R ∩ D).Finite :=
    hTfin.subset fun r hr => .inr ⟨hr.2, hr.1.1.2, (hT hr.1.1.1).2⟩
  -- the ends of the arcs
  have hends' : 2 * 𝒜.card ≤ ∑ A ∈ 𝒜, (RY A).ncard + (R ∩ D).ncard := by
    have harc : ∀ A ∈ 𝒜, A ⊆ Z ∧ A ∩ P.edge = A ∩ (D ∩ P.rim φ) ∧ (A ∩ P.edge).ncard = 2 := by
      intro A hA
      obtain ⟨a, ha, rfl⟩ := harcfin.mem_toFinset.1 hA
      have hsub := connectedComponentIn_subset Z a
      have heq : connectedComponentIn Z a ∩ P.edge =
          connectedComponentIn Z a ∩ (D ∩ P.rim φ) :=
        Set.ext fun z => ⟨fun h => ⟨h.1, (hsub h.1).1, h.2, (hsub h.1).2⟩,
          fun h => ⟨h.1, h.2.2.1⟩⟩
      exact ⟨hsub, heq, heq ▸ ncard_arc_inter_rim F hφ hD hF.off_cores htr hedge (hTZ ha)
        (hF.arcs_of_mem_discs hD (hTZ ha))⟩
    have hdisj : (𝒜 : Set (Set N)).PairwiseDisjoint fun A => R ∩ D ∩ A := by
      intro A hA A' hA' hne
      obtain ⟨a, ha, rfl⟩ := harcfin.mem_toFinset.1 hA
      obtain ⟨a', ha', rfl⟩ := harcfin.mem_toFinset.1 hA'
      exact disjoint_left.2 fun z hz hz' =>
        hne ((connectedComponentIn_eq hz.2).trans (connectedComponentIn_eq hz'.2).symm)
    have hone : ∀ A ∈ 𝒜, 2 ≤ (RY A).ncard + (R ∩ D ∩ A).ncard := fun A hA => by
      obtain ⟨hsub, heq, htwo⟩ := harc A hA
      have hfin : (A ∩ P.edge).Finite := finite_of_ncard_ne_zero (by omega)
      rw [← htwo]
      refine (ncard_le_ncard (fun r hr => ?_)
        ((hfin.subset fun r hr => hr.1).union (hRfin.subset inter_subset_left))).trans
        (ncard_union_le _ _)
      obtain ⟨a, ha, rfl⟩ := id (harcfin.mem_toFinset.1 hA)
      rcases hends _ (harcfin.mem_toFinset.1 hA) r hr with h | h
      · refine .inr ⟨⟨⟨⟨?_, hr.2⟩, h.mono fun z hz => ⟨hBbody hz.1, hz.2⟩⟩, (hsub hr.1).1⟩, hr.1⟩
        exact (component_subset_screen hD hT hTc harcs a ha hr.1).2
      · exact .inl ⟨hr, h⟩
    calc 2 * 𝒜.card = ∑ _A ∈ 𝒜, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ A ∈ 𝒜, ((RY A).ncard + (R ∩ D ∩ A).ncard) := Finset.sum_le_sum hone
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add_left
          (sum_ncard_le hRfin (fun A _ => inter_subset_left) hdisj) _
  -- the sutures
  have hsut : (D ∩ P.sutures).ncard ≤
      (F.body T ∩ P.sutures ∩ D).ncard + ∑ A ∈ 𝒜, (Y A ∩ P.sutures).ncard := by
    have hfin : (D ∩ P.sutures).Finite := hTfin.subset subset_union_left
    refine (ncard_le_ncard (t := F.body T ∩ P.sutures ∩ D ∪ ⋃ A ∈ 𝒜, Y A ∩ P.sutures)
      (fun z hz => ?_) (hfin.subset ?_)).trans
      ((ncard_union_le _ _).trans (Nat.add_le_add_left (Finset.set_ncard_biUnion_le _ _) _))
    · have hzT : z ∈ D \ T := ⟨hz.1, fun h => hcorner z hz (hT h).2⟩
      rcases hcover hzT with h | h
      · exact .inl ⟨⟨hBbody h, hz.2⟩, hz.1⟩
      · obtain ⟨A, hA, hzA⟩ := mem_iUnion₂.1 h
        exact .inr (mem_biUnion (harcfin.mem_toFinset.2 hA) ⟨hzA, hz.2⟩)
    · rintro z (h | h)
      · exact ⟨h.2, h.1.2⟩
      · obtain ⟨A, -, hz⟩ := mem_iUnion₂.1 h
        exact ⟨(connectedComponentIn_subset _ _ hz.1).1, hz.2⟩
  have hsideev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ A ∈ (𝒜 : Set (Set N)),
      ∑ᶠ E ∈ {E ∈ connectedComponentIn (D ∩ {z | 0 ≤ P.cutHeight φ δ z}) ''
          (D ∩ {z | 0 ≤ P.cutHeight φ δ z}) | E ⊆ Y A},
        (((E ∩ {z | P.cutHeight φ δ z = 0 ∧ P.cutSign φ z = 0}).ncard : ℤ) - 2) =
      ((Y A ∩ P.sutures).ncard : ℤ) + (RY A).ncard - 2 := by
    refine (eventually_all_finite 𝒜.finite_toSet).2 fun A hA => ?_
    have hgA := (hg A (harcfin.mem_toFinset.1 hA)).1
    obtain ⟨a, ha, rfl⟩ := harcfin.mem_toFinset.1 hA
    exact hF.sum_pieces_index_side hφ hD (hTZ ha) hgA
  filter_upwards [hsideev, hF.sum_pieces_index hφ hD, hbody, hF.eventually_cut_cores hφ,
    eventually_ncard_pieces F hφ hD hF.off_cores htr hedge, self_mem_nhdsWithin]
    with δ hside hsum htwo ⟨_, _, _, _, hbottom⟩ ⟨hfin, _⟩ (hδ : 0 < δ) x hx hxW
  set C := D ∩ {z | 0 ≤ P.cutHeight φ δ z}
  set f := fun E : Set N =>
    ((E ∩ {z | P.cutHeight φ δ z = 0 ∧ P.cutSign φ z = 0}).ncard : ℤ) - 2
  set E₀ := connectedComponentIn C x
  -- the other pieces on the side of the body do not reach the cores
  have hnonneg : ∀ E ∈ connectedComponentIn C '' C, E ≠ E₀ → (∀ A ∈ 𝒜, ¬ E ⊆ Y A) → 0 ≤ f E := by
    rintro _ ⟨u, hu, rfl⟩ hne hfar
    have hpre := (hbottom b (hDs hbD)).1
    rw [F.eq_of_mem_discs hD hbD] at hpre
    have hoff : ∀ z, 0 ≤ P.cutHeight φ δ z → φ z ≠ 1 := fun z hz h1 =>
      Piece.ne_one_of_mem_openCut (Piece.mem_openCut_of_cutHeight hδ hz) h1
    have huB : u ∈ B := by
      refine (hcover ⟨hu.1, fun h => hoff u hu.2 (hT h).2⟩).resolve_right fun h => ?_
      obtain ⟨A, hA, huA⟩ := mem_iUnion₂.1 h
      refine hfar A (harcfin.mem_toFinset.2 hA) ?_
      show connectedComponentIn C u ⊆ connectedComponentIn (D \ A) (g A)
      rw [connectedComponentIn_eq huA]
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hu) fun z hz => ?_
      obtain ⟨hzD, hz0⟩ := connectedComponentIn_subset _ _ hz
      refine ⟨hzD, fun hzA => hoff z hz0 ?_⟩
      obtain ⟨a, -, rfl⟩ := hA
      exact (connectedComponentIn_subset _ _ hzA).2
    have h := htwo u ⟨hDs hu.1, hu.2⟩ (hBbody huB) fun j => disjoint_left.2 fun v hv hvj => by
      rw [← connectedComponentIn_inter_disc hD hu] at hv
      obtain ⟨v₀, hv₀, hv₀W⟩ := hxW
      refine hne ((connectedComponentIn_eq hv).trans
        (Eq.trans ?_ (connectedComponentIn_eq hv₀).symm))
      exact connectedComponentIn_eq (hpre.subset_connectedComponentIn
        ⟨connectedComponentIn_subset _ _ hv₀, hv₀W⟩ inter_subset_left
        ⟨connectedComponentIn_subset _ _ hv, j, hvj⟩)
        |>.symm
    rw [← connectedComponentIn_inter_disc hD hu] at h
    simp only [f, sub_nonneg]
    exact_mod_cast h
  set Ps := hfin.toFinset
  set sidePieces := fun A => Ps.filter (· ⊆ Y A)
  have hpd : (𝒜 : Set (Set N)).PairwiseDisjoint sidePieces := by
    intro A hA A' hA' hne
    refine Finset.disjoint_left.2 fun E hE hE' => ?_
    obtain ⟨hE1, hEA⟩ := Finset.mem_filter.1 hE
    obtain ⟨u, hu, rfl⟩ := hfin.mem_toFinset.1 hE1
    exact disjoint_left.1 (hgd (harcfin.mem_toFinset.1 hA) (harcfin.mem_toFinset.1 hA') hne)
      (hEA (mem_connectedComponentIn hu))
      ((Finset.mem_filter.1 hE').2 (mem_connectedComponentIn hu))
  have hE₀ : E₀ ∈ Ps := hfin.mem_toFinset.2 (mem_image_of_mem _ hx)
  have hnot : E₀ ∉ 𝒜.biUnion sidePieces := fun h => by
    obtain ⟨A, hA, hE⟩ := Finset.mem_biUnion.1 h
    obtain ⟨v, hv, hvW⟩ := hxW
    exact disjoint_left.1 (hg A (harcfin.mem_toFinset.1 hA)).2
      (hWB ⟨(connectedComponentIn_subset _ _ hv).1, hvW⟩) ((Finset.mem_filter.1 hE).2 hv)
  have hsub : insert E₀ (𝒜.biUnion sidePieces) ⊆ Ps :=
    Finset.insert_subset hE₀ (Finset.biUnion_subset.2 fun A _ => Finset.filter_subset _ _)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := f) fun E hE hE' =>
    hnonneg E (hfin.mem_toFinset.1 hE) (fun h => hE' (h ▸ Finset.mem_insert_self _ _))
      fun A hA hEA => hE' (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨A, hA, Finset.mem_filter.2 ⟨hE, hEA⟩⟩))
  rw [Finset.sum_insert hnot, Finset.sum_biUnion hpd, ← finsum_mem_eq_finite_toFinset_sum f hfin,
    show ∑ᶠ E ∈ connectedComponentIn C '' C, f E = _ from hsum,
    Finset.sum_congr rfl (g := fun A => ((Y A ∩ P.sutures).ncard : ℤ) + (RY A).ncard - 2)
      fun A hA => by
        rw [← hside A hA, ← finsum_mem_coe_finset]
        exact finsum_mem_congr (by ext; simp [sidePieces, Ps]; rfl) fun _ _ => rfl,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hle
  simp only [f] at hle
  zify at hsut hends' ⊢
  linarith

omit hD
/-- If no piece of the body has a pocket, at small width the squares of a child cross the sutures at
most as often as the index of the body, in every frame of the child that keeps what reaches the
cores. -/
theorem IsTransversal.eventually_collarIndex_le_bodyIndex [SigmaCompactSpace N]
    [SimplyConnectedSpace N] (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ)
    (hE : IsConnected P.edge) (hchild : ∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.sutures.Nonempty)
    (hvis : ∀ x ∈ T, x ∈ closure (F.body T))
    (hbody : ∀ z ∈ F.body T, ∀ (s τ : ℝ) (R : Set N), ¬ F.IsPocket φ z s τ R) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P', P.IsChildOfWidth φ ε P' → ∀ F' : Frame O P',
      F.IsPrunedFrameOfChild F' → F'.collarIndex ≤ F.bodyIndex φ T := by
  classical
  replace hbody := hF.eventually_two_le_crossings hφ hN hm hE hchild hbody
  set R := {r ∈ T ∩ P.edge | ∃ᶠ z in 𝓝 r, z ∈ F.body T ∧ 0 < P.sign r * (φ z).im}
  set W := {z | ∃ i, F.core i z = 0}
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ D ∈ F.squares, ∀ x ∈ D ∩ {z | 0 ≤ P.cutHeight φ δ z},
      (connectedComponentIn (D ∩ {z | 0 ≤ P.cutHeight φ δ z}) x ∩ W).Nonempty →
      (connectedComponentIn (D ∩ {z | 0 ≤ P.cutHeight φ δ z}) x ∩
        {z | P.cutHeight φ δ z = 0 ∧ P.cutSign φ z = 0}).ncard ≤
      (F.body T ∩ P.sutures ∩ D).ncard + (R ∩ D).ncard := by
    refine (eventually_all_finite (F.finite_discs.subset fun D hD => hD.1)).2 ?_
    rintro D ⟨hD, i, b, hbD, hbi⟩
    exact eventually_ncard_square_piece_le hφ hF hD hT hTc harcs hvis hbody hbD hbi
  have hfin : ∀ D ∈ F.discs, (D ∩ P.sutures ∪ D ∩ P.rim φ).Finite := fun D hD =>
    finite_sutures_union_rim F hφ hD hF.off_cores
      (fun x hx => hF.off_sutures x (F.subset_discSet hD hx.1) hx.2)
      fun x hx => hF.transverse_edge x (F.subset_discSet hD hx)
  have hbfin : (F.body T ∩ P.sutures).Finite :=
    F.finite_discSet_inter_sutures.subset fun z hz => ⟨hz.1.1.1, hz.2⟩
  have hRfin : R.Finite := (F.finite_discs.biUnion hfin).subset fun z hz =>
    mem_biUnion (mem_image_of_mem _ (hT hz.1.1).1)
      (.inr ⟨mem_connectedComponentIn (hT hz.1.1).1, hz.1.2, (hT hz.1.1).2⟩)
  filter_upwards [hev, hF.eventually_cut_cores hφ] with ε hε ⟨_, _, _, _, hbottom⟩ P' hc F'
    ⟨⟨e, _, he, _⟩, hsub, hmax⟩
  set C := {z | 0 ≤ P.cutHeight φ ε z}
  -- the disc of a square of the child
  have hsq : ∀ E ∈ F'.squares, ∃ D ∈ F.squares, ∃ x ∈ D ∩ C,
      E = connectedComponentIn (D ∩ C) x ∧ E ⊆ P'.side ∧ (E ∩ W).Nonempty := by
    rintro _ ⟨⟨x, hx', rfl⟩, j, v, hv, hvj⟩
    have hx : x ∈ P'.side ∩ discSet P F.core F.disc := hsub hx'
    have hv' := connectedComponentIn_mono x hsub hv
    have hvW : v ∈ W := ⟨e j, (congrFun (he j).1 v).symm.trans hvj⟩
    rw [show connectedComponentIn (discSet P' F'.core F'.disc) x =
        connectedComponentIn (P'.side ∩ discSet P F.core F.disc) x from
      (connectedComponentIn_mono x hsub).antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hx)
          (hmax _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
            ⟨e j, v, hv', (congrFun (he j).1 v).symm.trans hvj⟩))] at hv ⊢
    have hvs : connectedComponentIn (P'.side ∩ discSet P F.core F.disc) x ⊆ P'.side :=
      (connectedComponentIn_subset _ _).trans inter_subset_left
    have hxC : x ∈ discSet P F.core F.disc ∩ C := ⟨hx.2, hc.cutHeight_nonneg hx.1⟩
    have heq : P'.side ∩ discSet P F.core F.disc = P'.side ∩ (discSet P F.core F.disc ∩ C) :=
      Set.ext fun y => ⟨fun h => ⟨h.1, h.2, hc.cutHeight_nonneg h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
    refine ⟨connectedComponentIn (discSet P F.core F.disc) x, ⟨mem_image_of_mem _ hx.2, e j, v,
      connectedComponentIn_mono x inter_subset_right hv,
      (congrFun (he j).1 v).symm.trans hvj⟩, x, ⟨mem_connectedComponentIn hx.2, hxC.2⟩, ?_, hvs,
      v, hv, hvW⟩
    rw [connectedComponentIn_inter_disc (mem_image_of_mem _ hx.2)
      ⟨mem_connectedComponentIn hx.2, hxC.2⟩, heq,
      hc.connectedComponentIn_inter_side inter_subset_right hxC hx.1]
  choose! p hp q hq hpq hside hW using hsq
  have hinj : InjOn p F'.squares := by
    intro E hE E' hE' h
    obtain ⟨v, hv, hvW⟩ := hW E hE
    obtain ⟨v', hv', hvW'⟩ := hW E' hE'
    rw [hpq E hE] at hv ⊢
    rw [hpq E' hE', ← h] at hv' ⊢
    have hpre := (hbottom _ (F.subset_discSet (hp E hE).1 (hq E hE).1)).1
    rw [F.eq_of_mem_discs (hp E hE).1 (hq E hE).1] at hpre
    rw [connectedComponentIn_eq hv, connectedComponentIn_eq hv']
    exact connectedComponentIn_eq (hpre.subset_connectedComponentIn
      ⟨connectedComponentIn_subset _ _ hv, hvW⟩ inter_subset_left
      ⟨connectedComponentIn_subset _ _ hv', hvW'⟩)
  have hsqfin : F'.squares.Finite := F'.finite_discs.subset fun E hE => hE.1
  have hFfin : F.squares.Finite := F.finite_discs.subset fun D hD => hD.1
  set G := fun D => (F.body T ∩ P.sutures ∩ D).ncard + (R ∩ D).ncard
  rw [collarIndex, finsum_mem_eq_finite_toFinset_sum _ hsqfin]
  calc ∑ E ∈ hsqfin.toFinset, (E ∩ P'.sutures).ncard ≤ ∑ E ∈ hsqfin.toFinset, G (p E) := by
        refine Finset.sum_le_sum fun E hE' => ?_
        have hE := hsqfin.mem_toFinset.1 hE'
        have hsut : E ∩ P'.sutures =
            E ∩ {z | P.cutHeight φ ε z = 0 ∧ P.cutSign φ z = 0} := by
          rw [hc.sutures_eq, hc.edge_eq]
          ext z
          exact ⟨fun h => ⟨h.1, h.2.1.2, h.2.2⟩, fun h => ⟨h.1, ⟨hside E hE h.1, h.2.1⟩, h.2.2⟩⟩
        rw [hsut]
        conv_lhs => rw [hpq E hE]
        exact hε _ (hp E hE) _ (hq E hE) (hpq E hE ▸ hW E hE)
    _ = ∑ D ∈ hsqfin.toFinset.image p, G D :=
        (Finset.sum_image (by simpa using hinj)).symm
    _ ≤ ∑ D ∈ hFfin.toFinset, G D := Finset.sum_le_sum_of_subset fun D hD => by
        obtain ⟨E, hE, rfl⟩ := Finset.mem_image.1 hD
        exact hFfin.mem_toFinset.2 (hp E (hsqfin.mem_toFinset.1 hE))
    _ ≤ F.bodyIndex φ T := by
        have hdisj : ∀ S : Set N,
            (hFfin.toFinset : Set (Set N)).PairwiseDisjoint fun D => S ∩ D := by
          intro S D hD D' hD' hne
          simp only [Set.Finite.coe_toFinset] at hD hD'
          exact disjoint_left.2 fun z hz hz' =>
            hne ((F.eq_of_mem_discs hD.1 hz.2).symm.trans (F.eq_of_mem_discs hD'.1 hz'.2))
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add (sum_ncard_le hbfin (fun D _ => inter_subset_left) (hdisj _))
          (sum_ncard_le hRfin (fun D _ => inter_subset_left) (hdisj _))

end Canon.Sutured.Frame

end
