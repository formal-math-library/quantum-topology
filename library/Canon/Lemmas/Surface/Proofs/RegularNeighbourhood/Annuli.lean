/-
A regular neighbourhood is pushed through the annuli onto a smaller domain.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CompletionExclusion
import Canon.Lemmas.Hyperbolic.PinchedFilling.SeamCollar
import Canon.Lemmas.RegularNeighbourhood.CollarPush
import Canon.Lemmas.Surface.Proofs.RegularNeighbourhood.Pieces
import Canon.Lemmas.Surface.TypeNormalForm

/-!
# Pushing a neighbourhood in

The region between a collared domain and a larger domain consists of discs and annuli.  The annuli
form a product, through which the larger domain is pushed onto the smaller one together with the
discs.

## Main definition

* `Surface.filledDomain`: a domain with the discs.

## Main result

* `Surface.IsRegionPieces.isotopic_filledDomain`
-/

open Set Function Topology HomologyTheories

noncomputable section

namespace Surface

open FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S] {g n : ℕ} {N D : Set S} {κ : Type}
  {β : κ → Circle × ℝ → S} {b : Fin n → Circle → S} {P : κ → Set S}

/-- The collared domain `D` with the pieces whose boundary it contains. -/
def filledDomain (D : Set S) (P : κ → Set S) : Set S :=
  D ∪ ⋃ i ∈ {i | frontier (P i) ⊆ D}, P i

/-- The side `z ↦ (k, z)` of a finite family. -/
theorem isOpenEmbedding_slice {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (k : Fin n) :
    IsOpenEmbedding fun p : Y × Z => ((k, p.1), p.2) :=
  .of_continuous_injective_isOpenMap (by fun_prop)
    (fun p q h => by simpa [Prod.ext_iff] using h) fun V hV => by
      rw [show (fun p : Y × Z => ((k, p.1), p.2)) '' V =
          {q | q.1.1 = k} ∩ (fun q => (q.1.2, q.2)) ⁻¹' V by
        ext ⟨⟨j, z⟩, t⟩
        simp [eq_comm, and_comm]]
      exact ((isOpen_discrete {k}).preimage (by fun_prop)).inter (hV.preimage (by fun_prop))

/-- **The annuli between the domains**, with their two circles. -/
theorem IsRegionPieces.exists_annulus (hS : IsOfType S g 0 0) (hb : ∀ k, IsEmbedding (b k))
    (hfr : frontier N = ⋃ k, range (b k)) (hD : IsCollaredDomain D β) (hDN : D ⊆ interior N)
    (hP : IsRegionPieces N D β b P) {i : κ} (hi : ¬ frontier (P i) ⊆ D) :
    ∃ k, frontier (P i) = (range fun z => β i (z, 0)) ∪ range (b k) ∧
      ∃ (F : Circle × unitInterval ≃ₜ P i) (ε δ : ℤˣ),
        (∀ z, (F (z, 0) : S) = β i (z ^ (ε : ℤ), 0)) ∧ ∀ z, (F (z, 1) : S) = b k (z ^ (δ : ℤ)) := by
  have hcD : ∀ z, β i (z, 0) ∈ D := fun z => (hD.mem_iff i z 0).2 le_rfl
  have hbD : ∀ k z, b k z ∉ D := fun k z h =>
    (hfr.symm.subset (mem_iUnion.2 ⟨k, z, rfl⟩)).2 (hDN h)
  obtain ⟨k, hk, hkf⟩ := (hP.isOfType i).resolve_left fun h =>
    hi (h.2.subset.trans (range_subset_iff.2 hcD))
  have hbP : ∀ z, b k z ∈ P i := fun z =>
    (hP.isClosed i).frontier_subset (hkf.superset (.inr ⟨z, rfl⟩))
  have hnp : ∀ x (hx : x ∈ P i), x ∈ frontier (P i) → ¬ IsPlanarAt (⟨x, hx⟩ : P i) :=
    fun x hx hxf => by
      obtain ⟨w, hw, hwx⟩ := (image_not_isPlanarAt_eq_frontier (hP.isClosed i) fun x _ =>
        isPlanarAt_of_isOfType hS x).symm.subset hxf
      rwa [← show w = ⟨x, hx⟩ from Subtype.ext hwx]
  obtain ⟨F, ε, δ, h0, h1⟩ := BordismPresentation.Markings.exists_cylinder_homeomorph hk
    (a := fun z => ⟨β i (z, 0), hP.circle_mem i z⟩) (b := fun z => ⟨b k z, hbP z⟩)
    (((hD.isOpenEmbedding i).continuous.comp (by fun_prop)).subtype_mk _)
    ((hb k).continuous.subtype_mk _)
    (fun z w h => congrArg Prod.fst ((hD.isOpenEmbedding i).injective (congrArg Subtype.val h)))
    (fun z w h => (hb k).injective (congrArg Subtype.val h))
    (fun z => hnp _ _ (hkf.superset (.inl ⟨z, rfl⟩)))
    (fun z => hnp _ _ (hkf.superset (.inr ⟨z, rfl⟩)))
    (disjoint_left.2 (by
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      exact hbD k w ((show b k w = β i (z, 0) from congrArg Subtype.val hw) ▸ hcD z)))
  exact ⟨k, hkf, F, ε, δ, fun z => congrArg Subtype.val (h0 z),
    fun z => congrArg Subtype.val (h1 z)⟩

/-- **Annuli are pushed in.** -/
theorem IsRegionPieces.isotopic_filledDomain (hS : IsOfType S g 0 0) [Finite κ] (hN : IsClosed N)
    (hreg : closure (interior N) = N) (hb : ∀ k, IsEmbedding (b k))
    (hbd : Pairwise fun k l => Disjoint (range (b k)) (range (b l)))
    (hfr : frontier N = ⋃ k, range (b k)) (hD : IsCollaredDomain D β)
    (hDN : D ⊆ interior N) (hP : IsRegionPieces N D β b P) :
    IsotopicWithCompactSupport N (filledDomain D P) := by
  have := hS.t2Space
  have := hS.compactSpace
  have hDc : IsClosed D := hD.isCompact.isClosed
  have hcD : ∀ i z, β i (z, 0) ∈ D := fun i z => (hD.mem_iff i z 0).2 le_rfl
  have hcP := hP.circle_mem
  have hbi : ∀ k z, b k z ∉ interior N := fun k z =>
    (hfr.symm.subset (mem_iUnion.2 ⟨k, z, rfl⟩)).2
  have hbD : ∀ k z, b k z ∉ D := fun k z h => hbi k z (hDN h)
  have hPN := hP.subset
  have hone : ∀ {i j x}, x ∈ P i → x ∈ P j → i = j := hP.eq_of_mem
  -- the discs
  have hdisc : ∀ i, frontier (P i) ⊆ D → frontier (P i) = range fun z => β i (z, 0) :=
    fun i hi => (hP.isOfType i).elim (·.2) fun ⟨k, _, h⟩ =>
      absurd (hi (h.superset (.inr (mem_range_self 1)))) (hbD k 1)
  have hnear := hP.mem_interior hD hDN
  set Y := filledDomain D P with hYdef
  have hDY : D ⊆ Y := subset_union_left
  have hPY : ∀ i, frontier (P i) ⊆ D → P i ⊆ Y := fun i hi x hx => .inr (mem_biUnion hi hx)
  have hYc : IsClosed Y := hDc.union ((toFinite _).isClosed_biUnion fun i _ => hP.isClosed i)
  have hYN : Y ⊆ interior N := by
    rintro x (hx | hx)
    · exact hDN hx
    · obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
      by_contra h
      exact h (hDN (hi ⟨subset_closure hx, fun h' => h (interior_mono (hPN i) h')⟩))
  let A := {i : κ // ¬ frontier (P i) ⊆ D}
  have hYA : ∀ (i : A), ∀ x ∈ P i, x ∈ Y → x ∈ D := fun i x hx hxY => by
    rcases hxY with h | h
    · exact h
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
      exact absurd (hone hx hxj ▸ hj) i.2
  have hup : ∀ (i : A) w t, β i (w, t) ∈ Y ↔ t ≤ 0 := fun i w t => by
    refine ⟨fun h => ?_, fun h => hDY ((hD.mem_iff i w t).2 h)⟩
    by_contra! ht
    -- the upper half of the band would be in a disc
    obtain ⟨j, hj, hxj⟩ : ∃ j, frontier (P j) ⊆ D ∧ β i (w, t) ∈ P j := by
      rcases h with h | h
      · exact absurd ((hD.mem_iff i w t).1 h) (not_le.2 ht)
      · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
        exact ⟨j, hj, hxj⟩
    have hpre : IsPreconnected (β i '' (univ ×ˢ Ioi 0)) :=
      (isPreconnected_univ.prod isPreconnected_Ioi).image _
        (hD.isOpenEmbedding i).continuous.continuousOn
    have hoff : ∀ x ∈ β i '' (univ ×ˢ Ioi 0), x ∉ D := by
      rintro _ ⟨⟨z, s⟩, ⟨-, hs⟩, rfl⟩ h'
      exact not_le.2 (mem_Ioi.1 hs) ((hD.mem_iff i z s).1 h')
    have hin : β i '' (univ ×ˢ Ioi 0) ⊆ interior (P j) := by
      refine ((isPreconnected_iff_subset_of_disjoint.1 hpre) (interior (P j)) (P j)ᶜ
        isOpen_interior (hP.isClosed j).isOpen_compl (fun x hx => ?_) ?_).resolve_right fun h' =>
          h' ⟨(w, t), ⟨trivial, ht⟩, rfl⟩ hxj
      · by_cases hxP : x ∈ P j
        · by_contra h'
          exact hoff x hx (hj ⟨subset_closure hxP, fun h'' => h' (.inl h'')⟩)
        · exact .inr hxP
      · ext x
        exact ⟨fun h' => h'.2.2 (interior_subset h'.2.1), False.elim⟩
    have h0 : β i (w, 0) ∈ P j := by
      refine (hP.isClosed j).closure_subset_iff.2 (hin.trans interior_subset)
        (image_closure_subset_closure_image (hD.isOpenEmbedding i).continuous
          ⟨(w, 0), ?_, rfl⟩)
      rw [closure_prod_eq, closure_Ioi]
      exact ⟨subset_closure trivial, self_mem_Ici⟩
    exact i.2 (hone h0 (hcP i w) ▸ hj)
  -- what is left are the annuli
  have hleft : N \ interior Y = ⋃ i : A, P i := by
    ext x
    constructor
    · rintro ⟨hxN, hxY⟩
      have key : ∀ i, x ∈ P i → x ∈ ⋃ i : A, P i := fun i hx => by
        by_cases hi : frontier (P i) ⊆ D
        · refine absurd ?_ hxY
          by_cases hxi : x ∈ interior (P i)
          · exact interior_mono (hPY i hi) hxi
          · obtain ⟨z, rfl⟩ := (hdisc i hi).subset ⟨subset_closure hx, hxi⟩
            exact interior_mono (union_subset hDY (hPY i hi)) (hnear i z)
        · exact mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩
      rcases hP.eq_union.subset hxN with hxD | hx
      · have : x ∈ frontier D := ⟨subset_closure hxD, fun h => hxY (interior_mono hDY h)⟩
        rw [hD.frontier_eq] at this
        obtain ⟨j, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 this
        obtain rfl : t = 0 := ht
        exact key j (hcP j z)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact key i hi
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      refine ⟨hPN i hi, fun h => ?_⟩
      obtain ⟨z, rfl⟩ := (hP.inter_eq i).subset ⟨hi, hYA i x hi (interior_subset h)⟩
      have h1 : ∀ᶠ t : ℝ in 𝓝 0, β i (z, t) ∈ interior Y :=
        (((hD.isOpenEmbedding i).continuous.comp (Continuous.prodMk_right z)).tendsto 0).eventually
          (isOpen_interior.mem_nhds h)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
      have := (hup i z (ε / 2)).1 (interior_subset (hball (by simp [abs_of_pos hε, hε])))
      linarith
  choose k hkf F ε δ hF0 hF1 using fun i : A => hP.exists_annulus hS hb hfr hD hDN i.2
  have hbP : ∀ (i : A) z, b (k i) z ∈ P i := fun i z =>
    (hP.isClosed i).frontier_subset ((hkf i).superset (.inr ⟨z, rfl⟩))
  -- the collar of the larger domain
  choose e he he0 using fun k => exists_band_of_isEmbedding hS (hb k)
  obtain ⟨c, hc, hc0⟩ := SkeinStructure.Guts.exists_isCollaredPiece hN hreg e he
    (by simpa only [he0] using hbd) (by simpa only [he0] using hfr)
  simp only [he0] at hc0
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have hki : Injective k := fun i j h => Subtype.ext (hone (hbP i 1) (h ▸ hbP j 1))
  let cY : (A × Circle) × ℝ → S := fun p => β p.1.1 (signPow (ε p.1.1) p.1.2, p.2)
  let cN : (A × Circle) × ℝ → S := fun p => c ((k p.1.1, signPow (δ p.1.1) p.1.2), p.2)
  let G : (A × Circle) × unitInterval → S := fun p => F p.1.1 (p.1.2, p.2)
  have hassoc : IsOpenEmbedding (Homeomorph.prodAssoc A Circle ℝ) := Homeomorph.isOpenEmbedding _
  have hcY : IsOpenEmbedding cY := by
    refine (Hyperbolic.PinchedFilling.isOpenEmbedding_of_discrete
      (f := fun p : A × (Circle × ℝ) => β p.1 (signPow (ε p.1) p.2.1, p.2.2)) (fun i => ?_)
      fun i j hij => ?_).comp hassoc
    · exact (hD.isOpenEmbedding i).comp
        ((signPow (ε i)).prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
    · exact (hD.pairwise_disjoint (Subtype.val_injective.ne hij)).mono
        (range_comp_subset_range _ (β i)) (range_comp_subset_range _ (β j))
  have hcN : IsOpenEmbedding cN := by
    refine (Hyperbolic.PinchedFilling.isOpenEmbedding_of_discrete
      (f := fun p : A × (Circle × ℝ) => c ((k p.1, signPow (δ p.1) p.2.1), p.2.2)) (fun i => ?_)
      fun i j hij => ?_).comp hassoc
    · exact hc.isOpenEmbedding.comp ((isOpenEmbedding_slice (k i)).comp
        ((signPow (δ i)).prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      exact hij (hki (congrArg (fun r => r.1.1) (hc.isOpenEmbedding.injective hq)).symm)
  have hG : Continuous G := by
    have : Continuous fun p : A × (Circle × unitInterval) => (F p.1 p.2 : S) :=
      continuous_prod_of_discrete_left.2 fun i => continuous_subtype_val.comp (F i).continuous
    exact this.comp (Homeomorph.prodAssoc A Circle unitInterval).continuous
  refine ComparisonTheorems.RegularNeighbourhood.isotopic_of_collars hYc hcY hcN
    (fun p t => hup p.1 _ t) (fun p t => hc.mem_iff _ t) ?_ ?_ hYN hG ?_ (fun p => hF0 p.1 p.2)
    (fun p => (hF1 p.1 p.2).trans (hc0 _ _).symm) ?_
  · rintro x ⟨hx, hxi⟩
    rw [hYc.closure_eq] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hleft.subset ⟨interior_subset (hYN hx), hxi⟩)
    obtain ⟨z, rfl⟩ := (hP.inter_eq i).subset ⟨hi, hYA i x hi hx⟩
    exact ⟨(i, (signPow (ε i)).symm z), congrArg (fun w => β i (w, 0))
      ((signPow (ε i)).apply_symm_apply z)⟩
  · rw [hfr]
    refine iUnion_subset fun l => range_subset_iff.2 fun z => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hleft.subset ⟨hN.frontier_subset
      (hfr.superset (mem_iUnion.2 ⟨l, z, rfl⟩)), fun h => hbi l z (hYN (interior_subset h))⟩)
    rcases (hkf i).subset ⟨subset_closure hi, fun h => hbi l z (interior_mono (hPN i) h)⟩ with
      ⟨w, hw⟩ | ⟨w, hw⟩
    · exact absurd ((show β i (w, 0) = b l z from hw) ▸ hcD i w) (hbD l z)
    · refine ⟨(i, (signPow (δ i)).symm w), ?_⟩
      show c ((k i, signPow (δ i) ((signPow (δ i)).symm w)), 0) = b l z
      rw [Homeomorph.apply_symm_apply, hc0, hw]
  · rintro ⟨⟨i, z⟩, s⟩ ⟨⟨j, w⟩, t⟩ h
    obtain rfl : i = j := Subtype.ext (hone (F i (z, s)).2
      ((show (F i (z, s) : S) = F j (w, t) from h) ▸ (F j (w, t)).2))
    have := (F i).injective (Subtype.ext h)
    simpa [Prod.ext_iff] using this
  · rw [hleft]
    ext x
    constructor
    · rintro ⟨⟨⟨i, z⟩, s⟩, rfl⟩
      exact mem_iUnion.2 ⟨i, (F i (z, s)).2⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨p, hp⟩ := (F i).surjective ⟨x, hi⟩
      exact ⟨((i, p.1), p.2), congrArg Subtype.val hp⟩

end Surface
