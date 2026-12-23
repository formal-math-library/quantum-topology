import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CommonDual
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.ExactPaths

/-!
# Classes keeping curves, and isotopies past steps

Two systems which contain given curves are joined by a class exact in them. An isotopy carries a
step to a step and commutes with it in the groupoid: for a simple step this is a face, and a
disjoint step is two simple steps through a system with a common dual of the two curves.

## Main results

* `CutVertex.exists_isExactIn`: a class exact in the curves kept;
* `CutVertex.IsDisjointStepAt.exists_simple`: the common dual of a disjoint step;
* `CutVertex.ofStep_comp_isotopy`: isotopies commute with steps.
-/

noncomputable section

open Set Function Relation CategoryTheory
open scoped Manifold ContDiff

namespace Canon.CutVertex

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {n : ℕ} {x y : CutVertex n F} {K : Set (Set F)}

/-- A system may be numbered anew. -/
theorem exists_renumber (x : CutVertex n F) (σ : Equiv.Perm (Fin n)) :
    ∃ z : CutVertex n F, (∀ i, z.curve i = x.curve (σ i)) ∧ z.ranges = x.ranges := by
  refine ⟨⟨fun i => x.curve (σ i), ⟨fun a b hab => x.isCutSystem.1 (σ.injective.ne hab), ?_⟩,
    fun γ hγ => ?_⟩, fun i => rfl, ?_⟩
  · rw [σ.surjective.iUnion_comp fun j => (x.curve j).range]
    exact x.isCutSystem.2
  · rw [σ.surjective.iUnion_comp fun j => (x.curve j).range]
    exact x.maximal γ (σ.forall_congr_right.1 hγ)
  · exact σ.surjective.range_comp fun j => (x.curve j).range

/-- Curves in different places are different. -/
theorem injective_range_curve (x : CutVertex n F) : Injective fun i => (x.curve i).range := by
  intro i j h
  by_contra hij
  have hd := x.isCutSystem.1 hij
  exact disjoint_left.1 hd ⟨0, rfl⟩ (h.subset ⟨0, rfl⟩)

/-- A system has as many curves as places. -/
theorem ncard_ranges (x : CutVertex n F) : x.ranges.ncard = n := by
  rw [ranges, ← image_univ, ncard_image_of_injective _ x.injective_range_curve, ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The curves kept are the curves in their places. -/
theorem biUnion_eq_sUnion (hK : K ⊆ x.ranges) :
    ⋃ i ∈ {i | (x.curve i).range ∈ K}, (x.curve i).range = ⋃₀ K := by
  ext p
  simp only [mem_iUnion, mem_ofPred_eq, mem_sUnion, exists_prop]
  refine ⟨fun ⟨i, hi, hp⟩ => ⟨_, hi, hp⟩, fun ⟨S, hS, hp⟩ => ?_⟩
  obtain ⟨i, rfl⟩ := hK hS
  exact ⟨i, hS, hp⟩

/-- The complement of curves of a system is open. -/
theorem isOpen_compl_sUnion [T2Space F] (hx : K ⊆ x.ranges) : IsOpen (⋃₀ K)ᶜ := by
  rw [← biUnion_eq_sUnion hx]
  exact isOpen_compl_iff.2 ((toFinite _).isClosed_biUnion fun j _ =>
    (x.curve j).isCompact_range.isClosed)

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- Systems containing given curves are joined by a class exact in them. -/
theorem exists_isExactIn (o : ManifoldOrientation (𝓡 2) F) (hx : K ⊆ x.ranges)
    (hy : K ⊆ y.ranges) : ∃ f : x ⟶ y, IsExactIn K f := by
  classical
  -- the curves kept get the same places
  set s : Set (Fin n) := {i | (x.curve i).range ∈ K}
  have hp : ∀ i : {i // i ∈ s}, ∃ j, (y.curve j).range = (x.curve i.1).range := fun i => hy i.2
  choose p hp using hp
  have hinj : Injective p := fun a b h =>
    Subtype.ext (x.injective_range_curve (show (x.curve a.1).range = (x.curve b.1).range by
      rw [← hp a, ← hp b, h]))
  set σ : Equiv.Perm (Fin n) := (Equiv.ofInjective p hinj).extendSubtype with hσ
  obtain ⟨y', hy', hry'⟩ := exists_renumber y σ
  have hxy : ∀ i ∈ s, (x.curve i).range = (y'.curve i).range := fun i hi => by
    rw [hy', hσ, Equiv.extendSubtype_apply_of_mem _ i hi]
    exact (hp ⟨i, hi⟩).symm
  set U := (⋃ i ∈ s, (x.curve i).range)ᶜ
  have hU : IsOpen U := isOpen_compl_iff.2 ((toFinite s).isClosed_biUnion fun i _ =>
    (x.curve i).isCompact_range.isClosed)
  let e : Fin (Fintype.card {i : Fin n // i ∉ s}) ≃ {i : Fin n // i ∉ s} :=
    (Fintype.equivFin _).symm
  have hys : IsSystemIn U fun k => y'.curve (e k) :=
    (show U = _ from congrArg compl (iUnion₂_congr hxy)).symm ▸ isSystemIn_compl y' s e
  have hlinks := reflTransGen_isSystemLink o hU (x.isCutSystem.isPreconnected_compl s)
    (isSystemIn_compl x s e) hys
  have hKV : ∀ S ∈ K, Disjoint S U := fun S hS => disjoint_compl_right.mono_left (by
    rw [biUnion_eq_sUnion hx]; exact subset_sUnion_of_mem hS)
  have hkeep : ∀ z : CutVertex n F, (∀ i ∈ s, (z.curve i).range = (x.curve i).range) →
      K ⊆ z.ranges := fun z hz S hS => by
    obtain ⟨i, rfl⟩ := hx hS
    exact ⟨i, hz i hS⟩
  obtain ⟨z, ⟨f, hf⟩, hzs, hze⟩ := exists_of_reflTransGen_isSystemLink o x s e subset_rfl
    (fun _ hw => hw) (fun _ => rfl) hlinks (P := fun z => ∃ f : x ⟶ z, IsExactIn K f)
    ⟨𝟙 x, .one x hx⟩
    (fun z z' g ⟨f, hf⟩ hg him _ _ =>
      have st : z.IsStep z' := .inl (.inl ⟨g, Equiv.refl _, hg.isCompactlyIsotopicToId, him⟩)
      ⟨f ≫ ofStep st, hf.comp
        (isExactIn_of_isotopy o hg (Equiv.refl _) him hKV hf.subset_ranges.2 st)⟩)
    (fun z z' k ⟨f, hf⟩ hk hs' _ =>
      ⟨f ≫ ofStep hk.isStep, hf.comp
        (.stepAt (.inr hk) hf.subset_ranges.2 (hkeep z' hs'))⟩)
  have hren : z.IsRenumbering y := ⟨σ, fun i => by
    rw [← hy']
    by_cases hi : i ∈ s
    · exact (hzs i hi).trans (hxy i hi)
    · rw [show i = e (e.symm ⟨i, hi⟩) by simp]
      exact hze _⟩
  exact ⟨f ≫ ofStep hren.isStep, hf.comp (.renumber hren hf.subset_ranges.2 hy)⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A simple step is no disjoint step. -/
theorem IsSimpleStepAt.not_disjoint {i : Fin n} (h : IsSimpleStepAt i x y) :
    ¬ Disjoint (x.curve i).range (y.curve i).range := fun hd => by
  have := h.1.2
  rw [hd.inter_eq, ncard_empty] at this
  exact zero_ne_one this

/-- The two curves of a disjoint step have a common dual, which completes the curves kept. -/
theorem IsDisjointStepAt.exists_simple (o : ManifoldOrientation (𝓡 2) F) {i : Fin n}
    (h : IsDisjointStepAt i x y) :
    ∃ u : CutVertex n F, IsSimpleStepAt i x u ∧ IsSimpleStepAt i u y := by
  set s : Set (Fin n) := {j | j ≠ i}
  set U := (⋃ j ∈ s, (x.curve j).range)ᶜ with hUdef
  have hUo : IsOpen U := isOpen_compl_iff.2 ((toFinite s).isClosed_biUnion fun j _ =>
    (x.curve j).isCompact_range.isClosed)
  have hUy : U = (⋃ j ∈ s, (y.curve j).range)ᶜ :=
    congrArg compl (iUnion₂_congr fun j hj => h.2 j hj)
  let e : Fin 1 ≃ {j : Fin n // j ∉ s} :=
    { toFun := fun _ => ⟨i, fun h => h rfl⟩
      invFun := fun _ => 0
      left_inv := fun k => (Subsingleton.elim _ _)
      right_inv := fun j => Subtype.ext (not_not.1 j.2).symm }
  have hx := isSystemIn_compl x s e
  have hy : IsSystemIn U fun k => y.curve (e k) := hUy ▸ isSystemIn_compl y s e
  have hya : IsPreconnected (U \ (y.curve i).range) := by
    have h' : IsPreconnected (U \ ⋃ _k : Fin 1, (y.curve i).range) := hy.isPreconnected
    rwa [iUnion_const (y.curve i).range] at h'
  have hxa : IsPreconnected (U \ (x.curve i).range) := by
    have h' : IsPreconnected (U \ ⋃ _k : Fin 1, (x.curve i).range) := hx.isPreconnected
    rwa [iUnion_const (x.curve i).range] at h'
  have hsep : ¬ IsPreconnected ((U \ (y.curve i).range) \ (x.curve i).range) := fun hc => by
    refine y.maximal (x.curve i) (fun j => ?_) (?_ : IsPreconnected _)
    · rcases eq_or_ne j i with rfl | hj
      · exact h.1.symm
      · rw [← h.2 j hj]
        exact x.isCutSystem.1 hj
    · convert hc using 2
      rw [hUy]
      ext p
      simp only [mem_compl_iff, mem_iUnion, mem_sdiff, not_exists, exists_prop, not_and]
      exact ⟨fun hp => ⟨fun j _ => hp j, hp i⟩, fun hp j => by
        rcases eq_or_ne j i with rfl | hj
        exacts [hp.2, hp.1 j hj]⟩
  obtain ⟨d, hd, htd, hd1⟩ := exists_dual o hUo (hx.subset 0) hxa
  obtain ⟨c, hc, hca, hca1, hcb, hcb1⟩ := exists_meetsOnce_both o hUo hUo subset_rfl (hx.subset 0)
    hd htd.symm (by rw [inter_comm]; exact hd1) (y.curve i) (hy.subset 0) h.1 hya hsep
  have hcs : IsSystemIn U fun _ : Fin 1 => c := by
    refine ⟨fun _ => hc, fun k l hkl => absurd (Subsingleton.elim k l) hkl, ?_⟩
    rw [iUnion_const]
    exact isPreconnected_diff_of_odd o hUo (x.isCutSystem.isPreconnected_compl s) hc (hx.subset 0)
      hca (by rw [hca1]; exact odd_one)
  obtain ⟨u, hus, hue⟩ := exists_eq_of_isSystemIn o x s e hcs
  have hui : u.curve i = c := hue 0
  refine ⟨u, ⟨?_, fun j hj => by rw [hus j hj]⟩, ⟨?_, fun j hj => by rw [hus j hj, h.2 j hj]⟩⟩
  · rw [hui]
    exact ⟨hca.symm, by rw [inter_comm]; exact hca1⟩
  · rw [hui]
    exact ⟨hcb, hcb1⟩

/-- An isotopy carrying the ends of a step to the ends of another commutes with them. -/
theorem ofStep_comp_isotopy (o : ManifoldOrientation (𝓡 2) F) {x' y' : CutVertex n F} {i : Fin n}
    {g : F → F} (σ : Equiv.Perm (Fin n)) (hg : IsCompactlyIsotopicToId (𝓡 2) g)
    (hx : ∀ j, g '' (x.curve j).range = (x'.curve (σ j)).range)
    (hy : ∀ j, g '' (y.curve j).range = (y'.curve (σ j)).range) (h : IsStepAt i x y)
    (h' : IsStepAt (σ i) x' y') (sx : x.IsStep x') (sy : y.IsStep y') :
    ofStep sx ≫ ofStep h'.isStep = ofStep h.isStep ≫ ofStep sy := by
  obtain ⟨φ, rfl⟩ := hg.isIsotopicToIdIn_univ.exists_diffeomorph
  have hiff : Disjoint (x.curve i).range (y.curve i).range ↔
      Disjoint (x'.curve (σ i)).range (y'.curve (σ i)).range := by
    rw [← hx, ← hy]
    exact (disjoint_image_iff φ.injective).symm
  rcases h with h | h
  · obtain ⟨h'⟩ | h' := h'
    swap
    · exact absurd (hiff.1 h.1) h'.not_disjoint
    obtain ⟨u, hxu, huy⟩ := h.exists_simple o
    obtain ⟨u', hu', -⟩ := exists_renumber (u.map φ) σ.symm
    have hu : ∀ j, φ '' (u.curve j).range = (u'.curve (σ j)).range := fun j => by
      rw [hu', σ.symm_apply_apply, range_map_curve]
    -- the images of simple steps are simple
    have hmap : ∀ {a b a' b' : CutVertex n F},
        (∀ j, φ '' (a.curve j).range = (a'.curve (σ j)).range) →
        (∀ j, φ '' (b.curve j).range = (b'.curve (σ j)).range) →
        IsSimpleStepAt i a b → IsSimpleStepAt (σ i) a' b' := by
      intro a b a' b' ha hb hab
      refine ⟨⟨(hab.1.1.mapDiffeomorph φ).of_range_eq
        (by rw [← ha, SimpleClosedCurve.range_mapDiffeomorph])
        (by rw [← hb, SimpleClosedCurve.range_mapDiffeomorph]), ?_⟩, fun j hj => ?_⟩
      · rw [← ha, ← hb, ← image_inter (f := ⇑φ) φ.injective,
          ncard_image_of_injective (f := ⇑φ) _ φ.injective]
        exact hab.1.2
      · obtain ⟨k, rfl⟩ := σ.surjective j
        rw [← ha, ← hb, hab.2 k fun h => hj (h ▸ rfl)]
    have su : u.IsStep u' := .inl (.inl ⟨φ, σ, hg, hu⟩)
    have h₁ := hmap hx hu hxu
    have h₂ := hmap hu hy huy
    have e₁ := ofStep_comp_transport (h₁ := sx) (h₂ := h₁.isStep) (h₃ := hxu.isStep) (h₄ := su)
      φ σ hg hx hu ⟨i, hxu⟩ ⟨σ i, h₁⟩
    have e₂ := ofStep_comp_transport (h₁ := su) (h₂ := h₂.isStep) (h₃ := huy.isStep) (h₄ := sy)
      φ σ hg hu hy ⟨i, huy⟩ ⟨σ i, h₂⟩
    have f := ofStep_comp_slide h huy.symm hxu
    have f' := ofStep_comp_slide h' h₂.symm h₁
    have k : ofStep (IsStepAt.isStep (.inl h)) = ofStep hxu.isStep ≫ ofStep huy.isStep := by
      rw [← f, Category.assoc, ofStep_comp_ofStep_symm, Category.comp_id]
    have k' : ofStep (IsStepAt.isStep (.inl h')) = ofStep h₁.isStep ≫ ofStep h₂.isStep := by
      rw [← f', Category.assoc, ofStep_comp_ofStep_symm, Category.comp_id]
    rw [k, k', ← Category.assoc, e₁, Category.assoc, e₂, Category.assoc]
  · obtain h' | h' := h'
    · exact absurd (hiff.2 h'.1) h.not_disjoint
    exact ofStep_comp_transport φ σ hg hx hy ⟨i, h⟩ ⟨σ i, h'⟩

end Canon.CutVertex
