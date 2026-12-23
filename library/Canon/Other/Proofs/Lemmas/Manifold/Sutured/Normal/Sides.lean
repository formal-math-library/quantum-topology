import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.FilledSphere
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic
import Mathlib.Combinatorics.Hall.Basic

/-!
# Sides of the sutures away from small parts

When no component of the edge off the filled sutures caps to a sphere, each part that caps to a
disc or an annulus can be given a suture of its own, that is not filled, from whose band on that
part the side points away: Hall's condition fails only at parts that close up to a sphere.

## Main results

* `Canon.Sutured.Piece.exists_isSideChoice_away`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

/-- Vertices of two sides with edges to the other side have distinct edges unless some set of them
closes up minimally with two edge ends fewer than twice its size. -/
private theorem exists_injective_or_tight {ι α : Type*} [Finite ι] (t : ι → Finset α)
    (side : ι → Bool)
    (hside : ∀ i j, side i = side j → ∀ a, a ∈ t i → a ∈ t j → i = j) :
    (∃ f : ι → α, Injective f ∧ ∀ i, f i ∈ t i) ∨
      ∃ S : Finset ι, S.Nonempty ∧ ∑ i ∈ S, (t i).card + 2 = 2 * S.card ∧
        (∀ i ∈ S, ∀ a ∈ t i, ∀ b, ∃ j ∈ S, side j = b ∧ a ∈ t j) ∧
        ∀ T ⊆ S, T.Nonempty → (∀ i ∈ S, ∀ j ∈ T, ∀ a, a ∈ t i → a ∈ t j → i ∈ T) → T = S := by
  classical
  have := Fintype.ofFinite ι
  refine or_iff_not_imp_left.2 fun hnf => ?_
  rw [← Finset.all_card_le_biUnion_card_iff_exists_injective t] at hnf
  push Not at hnf
  obtain ⟨S₀, hS₀⟩ := hnf
  obtain ⟨S, hS, hmin⟩ := (Finset.univ.filter fun S : Finset ι => (S.biUnion t).card < S.card
    ).exists_min_image Finset.card ⟨S₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS₀⟩⟩
  have hlt : (S.biUnion t).card < S.card := (Finset.mem_filter.1 hS).2
  have hhall : ∀ T : Finset ι, T ⊂ S → T.card ≤ (T.biUnion t).card := fun T hT => not_lt.1
    fun h => (Finset.card_lt_card hT).not_ge (hmin T (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
  obtain ⟨i₀, hi₀⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have heq : (S.biUnion t).card + 1 = S.card := by
    have h1 := hhall _ (Finset.erase_ssubset hi₀)
    have h2 := Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left t
      (Finset.erase_subset i₀ S))
    rw [Finset.card_erase_of_mem hi₀] at h1
    omega
  have hboth : ∀ i ∈ S, ∀ a ∈ t i, ∀ b, ∃ j ∈ S, side j = b ∧ a ∈ t j := by
    intro i hi a ha b
    by_contra hcon
    push Not at hcon
    have hb : side i ≠ b := fun h => hcon i hi h ha
    have hsub : (S.erase i).biUnion t ⊆ (S.biUnion t).erase a := fun c hc => by
      obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.1 hc
      obtain ⟨hji, hjS⟩ := Finset.mem_erase.1 hj
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_biUnion.2 ⟨j, hjS, hcj⟩⟩
      rintro rfl
      refine hji (hside j i ?_ c hcj ha)
      have hjb : side j ≠ b := fun h => hcon j hjS h hcj
      cases hs : side j <;> cases hs' : side i <;> cases b <;> simp_all
    have h1 := hhall _ (Finset.erase_ssubset hi)
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_biUnion.2 ⟨i, hi, ha⟩)] at h2
    rw [Finset.card_erase_of_mem hi] at h1
    have := Finset.card_pos.2 ⟨a, Finset.mem_biUnion.2 ⟨i, hi, ha⟩⟩
    omega
  have htwo : ∀ a ∈ S.biUnion t, (S.filter fun i => a ∈ t i).card = 2 := fun a ha => by
    obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨p, hp, hps, hap⟩ := hboth i hi a hai true
    obtain ⟨q, hq, hqs, haq⟩ := hboth i hi a hai false
    have hpq : p ≠ q := fun h => by simp [h, hqs] at hps
    rw [show S.filter (fun i => a ∈ t i) = {p, q} from ?_, Finset.card_pair hpq]
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, haj⟩ => ?_, ?_⟩
    · cases hs : side j
      · exact Or.inr (hside j q (hs.trans hqs.symm) a haj haq)
      · exact Or.inl (hside j p (hs.trans hps.symm) a haj hap)
    · rintro (rfl | rfl)
      exacts [⟨hp, hap⟩, ⟨hq, haq⟩]
  refine ⟨S, ⟨i₀, hi₀⟩, ?_, hboth, fun T hTS hT hcl => ?_⟩
  · have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun i a => a ∈ t i)
      (s := S) (t := S.biUnion t)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul,
      Finset.sum_congr rfl fun i hi => congrArg Finset.card (show (S.biUnion t).filter
        (fun a => a ∈ t i) = t i from Finset.ext fun a => by
          simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨And.right, fun ha => ⟨⟨i, hi, ha⟩, ha⟩⟩)] at h
    omega
  · by_contra hne
    have hss : T ⊂ S := hTS.ssubset_of_ne hne
    obtain ⟨i, hi⟩ := hT
    have hss' : S \ T ⊂ S := Finset.sdiff_ssubset hTS ⟨i, hi⟩
    have hdis : Disjoint (T.biUnion t) ((S \ T).biUnion t) := Finset.disjoint_left.2
      fun a ha ha' => by
        obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.1 ha
        obtain ⟨k, hk, hak⟩ := Finset.mem_biUnion.1 ha'
        obtain ⟨hkS, hkT⟩ := Finset.mem_sdiff.1 hk
        exact hkT (hcl k hkS j hj a hak haj)
    have h1 := hhall T hss
    have h2 := hhall _ hss'
    have h3 := Finset.card_le_card (show T.biUnion t ∪ (S \ T).biUnion t ⊆ S.biUnion t from
      Finset.union_subset (Finset.biUnion_subset_biUnion_of_subset_left t hTS)
        (Finset.biUnion_subset_biUnion_of_subset_left t Finset.sdiff_subset))
    rw [Finset.card_union_of_disjoint hdis] at h3
    rw [Finset.card_sdiff_of_subset hTS] at h2
    have := Finset.card_le_card hTS
    omega

namespace Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {δ : ℝ}

/-- A choice of sides that is one exactly at some circles of sutures that are not filled. -/
theorem exists_isSideChoice_eq (hδ : δ ≤ 1) (O : Set (Set N)) :
    ∃ o, P.IsSideChoice δ o ∧ ∀ x ∈ P.sutures,
      (connectedComponentIn P.sutures x ∈ O → o x = 1) ∧
        (connectedComponentIn P.sutures x ∉ O → o x = 0) := by
  obtain ⟨m, e, hm, he, hes, her, he0⟩ := P.exists_openBand
  have hm0 : 0 < m := by linarith
  have : CompactSpace P.sutures := isCompact_iff_compactSpace.1 P.isCompact_sutures
  have := P.hasArcs_sutures.locallyConnectedSpace
  set G : Set P.sutures := {a | connectedComponentIn P.sutures a.1 ∈ O}
  have hG : IsClopen G := by
    have key : ∀ a a' : P.sutures, a' ∈ connectedComponent a → (a' ∈ G ↔ a ∈ G) := fun a a' h => by
      have h' : a'.1 ∈ connectedComponentIn P.sutures a.1 := by
        rw [connectedComponentIn_eq_image a.2]
        exact ⟨a', h, rfl⟩
      simp only [G, mem_ofPred_eq, connectedComponentIn_eq h']
    exact ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun a ha => mem_of_superset
      (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
        fun a' ha' h => ha ((key a a' ha').1 h)),
      isOpen_iff_mem_nhds.2 fun a ha => mem_of_superset
        (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
          fun a' ha' => (key a a' ha').2 ha⟩
  set Q : Set P.sutures → Set N := fun A =>
    (fun p => (e p).1) '' (A ×ˢ (Subtype.val ⁻¹' Icc (-(1 / m)) (1 / m)))
  have hQc : ∀ A, IsClosed A → IsClosed (Q A) := fun A hA => by
    refine (IsCompact.image (hA.isCompact.prod (Subtype.isCompact_iff.2 ?_))
      (continuous_subtype_val.comp he.continuous)).isClosed
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (Icc_subset_Ioo (neg_lt_neg
      ((div_lt_one hm0).2 hm)) ((div_lt_one hm0).2 hm))]
    exact isCompact_Icc
  have hd : Disjoint (Q Gᶜ) (Q G) := disjoint_left.2 fun z hz hz' => by
    obtain ⟨p, hp, rfl⟩ := hz
    obtain ⟨q, hq, hqp⟩ := hz'
    exact hp.1 (he.injective (Subtype.ext hqp) ▸ hq.1)
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨f, hf0, hf1, hfI⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := (⊤ : ℕ∞))
    (hQc _ hG.compl.isClosed) (hQc _ hG.isClosed) hd
  have hQ : ∀ a : P.sutures, ∀ A : Set P.sutures, a ∈ A → a.1 ∈ Q A := fun a A ha =>
    ⟨(a, ⟨0, by norm_num⟩), ⟨ha, by simp [hm0.le]⟩, he0 a⟩
  refine ⟨f, ⟨f.contMDiff, hfI, fun x hx hs => ?_⟩, fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨⟨a, s⟩, hp⟩ := her ⟨x, hx⟩ (lt_of_le_of_lt (hs.trans hδ) hm)
    obtain rfl : (e (a, s)).1 = x := congrArg Subtype.val hp
    have hs' : s.1 ∈ Icc (-(1 / m)) (1 / m) := by
      rw [hes, abs_mul, abs_of_pos hm0] at hs
      refine abs_le.1 ?_
      rw [le_div_iff₀ hm0]
      linarith
    by_cases ha : a ∈ G
    · exact Or.inr ((Filter.Eventually.filter_mono (nhds_le_nhdsSet
        (show (e (a, s)).1 ∈ Q G from ⟨(a, s), ⟨ha, hs'⟩, rfl⟩)) hf1))
    · exact Or.inl ((Filter.Eventually.filter_mono (nhds_le_nhdsSet
        (show (e (a, s)).1 ∈ Q Gᶜ from ⟨(a, s), ⟨ha, hs'⟩, rfl⟩)) hf0))
  · exact hf1.self_of_nhdsSet x (hQ ⟨x, hx⟩ G h)
  · exact hf0.self_of_nhdsSet x (hQ ⟨x, hx⟩ Gᶜ h)

/-- Sides of the sutures away from each part that caps to a disc or an annulus. -/
theorem exists_isSideChoice_away (hN : IsOrientableManifold 3 N) (hs : ¬ P.HasFilledSphere)
    (hδ : δ ≤ 1) :
    ∃ o, P.IsSideChoice δ o ∧ (∀ x ∈ P.filled, o x = 0) ∧
      (∀ x ∈ P.rPlus, let K := connectedComponentIn P.rPlus x
        (K ∩ (P.sutures \ P.filled)).Nonempty → 0 ≤ eulerCharacteristic K +
          (connectedComponentIn P.filled '' (P.filled ∩ K)).ncard →
        ∃ y ∈ K ∩ (P.sutures \ P.filled), o y = 1) ∧
      ∀ x ∈ P.rMinus, let K := connectedComponentIn P.rMinus x
        (K ∩ (P.sutures \ P.filled)).Nonempty → 0 ≤ eulerCharacteristic K +
          (connectedComponentIn P.filled '' (P.filled ∩ K)).ncard →
        ∃ y ∈ K ∩ (P.sutures \ P.filled), o y = 0 := by
  classical
  let bad : Bool × Set N → Prop := fun v => v.2 ∈ connectedComponentIn (P.part v.1) '' P.part v.1 ∧
    (v.2 ∩ (P.sutures \ P.filled)).Nonempty ∧
    0 ≤ eulerCharacteristic v.2 + (connectedComponentIn P.filled '' (P.filled ∩ v.2)).ncard
  have hfin : {v | bad v}.Finite := by
    refine ((finite_singleton true).prod (P.finite_parts true).1 |>.union
      ((finite_singleton false).prod (P.finite_parts false).1)).subset ?_
    rintro ⟨b, v⟩ hv
    cases b
    exacts [Or.inr ⟨rfl, hv.1⟩, Or.inl ⟨rfl, hv.1⟩]
  have := hfin.to_subtype
  let t : {v | bad v} → Finset (Set N) := fun v => (P.finite_freeCircles v.1.2).toFinset
  have hmem : ∀ (v : {v | bad v}) (a : Set N),
      a ∈ t v ↔ a ∈ P.freeCircles v.1.2 := fun v a => Set.Finite.mem_toFinset _
  -- a circle in a part holds only points of it
  have hcirc : ∀ (v : {v | bad v}) (a : Set N), a ∈ P.freeCircles v.1.2 →
      ∀ z ∈ a, z ∈ v.1.2 ∧ connectedComponentIn P.sutures z = a ∧ z ∈ P.sutures \ P.filled := by
    rintro ⟨⟨b, K⟩, hK, hne, hcap⟩ _ ⟨u, hu, rfl⟩ z hz
    obtain ⟨x, _, hxK⟩ := hK
    change u ∈ K ∩ (P.sutures \ P.filled) at hu
    obtain rfl : connectedComponentIn (P.part b) x = K := hxK
    refine ⟨?_, (connectedComponentIn_eq hz).symm, connectedComponentIn_subset _ _ hz, fun hf => ?_⟩
    · show z ∈ connectedComponentIn (P.part b) x
      rw [connectedComponentIn_eq hu.1]
      exact connectedComponentIn_mono u (sutures_subset_part b) hz
    · refine hu.2.2 (P.filled_components z hf ?_)
      change u ∈ connectedComponentIn P.sutures z
      rw [← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn hu.2.1
  have hside : ∀ v w : {v | bad v}, v.1.1 = w.1.1 → ∀ a, a ∈ t v → a ∈ t w → v = w := by
    intro v w hvw a hv hw
    obtain ⟨z, hz, hza⟩ := (hmem v a).1 hv
    obtain ⟨hzw, -, -⟩ := hcirc w a ((hmem w a).1 hw) z (hza ▸ mem_connectedComponentIn hz.2.1)
    obtain ⟨x, -, hx⟩ := v.2.1
    obtain ⟨x', -, hx'⟩ := w.2.1
    refine Subtype.ext (Prod.ext hvw ?_)
    rw [← hx, ← hx']
    have hzv := hz.1
    rw [← hx] at hzv
    rw [← hx'] at hzw
    rw [connectedComponentIn_eq hzv, connectedComponentIn_eq hzw, hvw]
  rcases exists_injective_or_tight t (fun v => v.1.1) hside with ⟨f, hfi, hft⟩ |
    ⟨S, hS, hsum, hboth, hmin⟩
  swap
  · -- a tight family caps to a sphere
    refine absurd (hasFilledSphere_of_parts hN (S.image Subtype.val) (hS.image _) ?_ ?_ ?_ ?_ ?_ ?_)
      hs
    all_goals try simp only [Finset.mem_image]
    · rintro _ ⟨v, -, rfl⟩; exact v.2.1
    · rintro _ ⟨v, -, rfl⟩; exact v.2.2.1.image _
    · rintro _ ⟨v, -, rfl⟩; exact v.2.2.2
    · rintro _ ⟨v, hv, rfl⟩ z hz b
      obtain ⟨w, hw, hwb, haw⟩ := hboth v hv _ ((hmem v _).2 ⟨z, hz, rfl⟩) b
      exact ⟨w.1, ⟨w, hw, rfl⟩, hwb,
        (hcirc w _ ((hmem w _).1 haw) z (mem_connectedComponentIn hz.2.1)).1⟩
    · rw [Finset.sum_image (by simp [Set.InjOn]),
        Finset.card_image_of_injective _ Subtype.val_injective, ← hsum]
      simp only [t, ncard_eq_toFinset_card _ (P.finite_freeCircles _)]
    · intro T hT hTne hcl
      have hT' : S.filter (fun v => v.1 ∈ T) = S := by
        refine hmin _ (Finset.filter_subset _ _) ?_ fun v hv w hw a hav haw => ?_
        · obtain ⟨u, hu⟩ := hTne
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hT hu)
          exact ⟨v, Finset.mem_filter.2 ⟨hv, hu⟩⟩
        · obtain ⟨z, hz, hza⟩ := (hmem v a).1 hav
          obtain ⟨hzw, -, hzs⟩ :=
            hcirc w a ((hmem w a).1 haw) z (hza ▸ mem_connectedComponentIn hz.2.1)
          exact Finset.mem_filter.2 ⟨hv, hcl v.1 ⟨v, hv, rfl⟩ w.1 (Finset.mem_filter.1 hw).2
            ⟨z, ⟨hz.1, hzw⟩, hzs⟩⟩
      refine Finset.Subset.antisymm hT fun u hu => ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      rw [← hT'] at hv
      exact (Finset.mem_filter.1 hv).2
  obtain ⟨o, ho, hov⟩ := exists_isSideChoice_eq (P := P) hδ {a | ∃ v, v.1.1 = true ∧ f v = a}
  have hget : ∀ v, ∃ z ∈ v.1.2 ∩ (P.sutures \ P.filled),
      connectedComponentIn P.sutures z = f v := fun v => by
    obtain ⟨z, hz, hzf⟩ := (hmem v _).1 (hft v)
    exact ⟨z, hz, hzf⟩
  refine ⟨o, ho, fun x hx => (hov x (P.filled_subset hx)).2 ?_, ?_, ?_⟩
  · rintro ⟨v, -, hvx⟩
    obtain ⟨-, -, -, hxf⟩ := hcirc v _ ((hmem v _).1 (hft v)) x
      (hvx ▸ mem_connectedComponentIn (P.filled_subset hx))
    exact hxf hx
  · intro x hx K hne' hcap
    let v : {v | bad v} := ⟨(true, K), ⟨x, hx, rfl⟩, hne', hcap⟩
    obtain ⟨z, hz, hzf⟩ := hget v
    exact ⟨z, hz, (hov z hz.2.1).1 ⟨v, rfl, hzf.symm⟩⟩
  · intro x hx K hne' hcap
    let v : {v | bad v} := ⟨(false, K), ⟨x, hx, rfl⟩, hne', hcap⟩
    obtain ⟨z, hz, hzf⟩ := hget v
    refine ⟨z, hz, (hov z hz.2.1).2 ?_⟩
    rintro ⟨w, hw, hwz⟩
    rw [hfi (hwz.trans hzf)] at hw
    exact Bool.false_ne_true hw

end Sutured.Piece

end Canon

end
