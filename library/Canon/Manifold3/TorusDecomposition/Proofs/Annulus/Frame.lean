/-
The boundary tori of a manifold cut along an annulus.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.Rims
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Manifold
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic

/-!
# The boundary tori of a manifold cut along an annulus

The boundary components of the cut manifold at the two sides of the band are tori made of the
sides and of the annuli that the band leaves of the boundary tori at its rims: one torus of four
annuli or two tori of two.  Their coordinates can be chosen with the circles of the band among
the circles `{u} × S¹`; a Klein bottle is excluded by orientability.

## Main results

* `NormalSurfaces.AnnulusCut.exists_sideTori`: the tori and their coordinates.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace NormalSurfaces.AnnulusCut

variable {X : Type} [TopologicalSpace X] {c : (Circle × I) × ℝ → X}

/-- An annulus closed up to an open and closed part of the boundary of the cut manifold makes a
boundary torus. -/
private theorem exists_torus_of_loop [CompactSpace X] (hc : IsBand c)
    (hXo : Manifold3.IsOrientableManifold X) (hM : Canon.IsTopologicalManifoldWithBoundary 3 X)
    (e : C(Circle × I, X)) (hi : InjOn e {p | p.2 ≠ 1}) (hi1 : Injective fun z => e (z, 1))
    (hend : circleAt e 1 = circleAt e 0) (hsub : range e ⊆ cut c)
    (hbd : ∀ x : cut c, (x : X) ∈ range e → x ∈ Canon.manifoldBoundary 3 (cut c)) {W : Set X}
    (hW : IsClosed W) (hd : Disjoint (range e) W)
    (hcov : ∀ x : cut c, x ∈ Canon.manifoldBoundary 3 (cut c) → (x : X) ∈ range e ∪ W) :
    ∃ Φ : C(Circle × Circle, X), Injective Φ ∧ range Φ = range e ∧
      (∀ x : cut c, (x : X) ∈ range e →
        range e = Subtype.val '' connectedComponentIn (Canon.manifoldBoundary 3 (cut c)) x) ∧
      ∀ C ∈ circlesOf e, ∃ u, (range fun z => Φ (u, z)) = C := by
  have := hM.t2Space
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  set Y : Set (cut c) := Subtype.val ⁻¹' range e
  have hY : IsClosed Y := (isCompact_range e.continuous).isClosed.preimage continuous_subtype_val
  have hsubY : Y ⊆ Canon.manifoldBoundary 3 (cut c) := fun x hx => hbd x hx
  have hopen : IsOpen (Subtype.val ⁻¹' Y : Set (Canon.manifoldBoundary 3 (cut c))) := by
    have : (Subtype.val ⁻¹' Y : Set (Canon.manifoldBoundary 3 (cut c))) =
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' W))ᶜ := by
      ext x
      exact ⟨fun hx hx' => disjoint_left.1 hd hx hx', fun hx => (hcov x x.2).resolve_right hx⟩
    rw [this]
    exact ((hW.preimage continuous_subtype_val).preimage continuous_subtype_val).isOpen_compl
  let e' : C(Circle × I, Y) := ⟨fun p => ⟨⟨e p, hsub ⟨p, rfl⟩⟩, p, rfl⟩,
    (e.continuous.subtype_mk _).subtype_mk _⟩
  have hs : Surjective e' := fun ⟨⟨y, hy⟩, p, hp⟩ => ⟨p, Subtype.ext (Subtype.ext hp)⟩
  let val : C(Y, X) := ⟨fun y => y.1.1, by fun_prop⟩
  have hval : Injective val := fun a b h => Subtype.ext (Subtype.ext h)
  have hlev : ∀ t, circleAt e t = val '' circleAt e' t := fun t => by
    rw [circleAt, circleAt, ← range_comp]
    rfl
  rcases exists_loopCoordinates e' hs (fun p hp q hq h => hi hp hq (congrArg val h))
    (fun z w h => hi1 (congrArg val h))
    (image_injective.2 hval (by rw [← hlev, ← hlev, hend])) with ⟨Φ, hΦ⟩ | ⟨q, hq⟩
  · refine ⟨val.comp Φ, hval.comp Φ.injective, ?_, fun x hx => ?_, ?_⟩
    · refine (Φ.surjective.range_comp val).trans ?_
      ext y
      exact ⟨fun ⟨⟨x, hx⟩, h⟩ => h ▸ hx, fun hy => ⟨⟨⟨y, hsub hy⟩, hy⟩, rfl⟩⟩
    · have hval' : Subtype.val '' Y = range e :=
        (Subtype.image_preimage_coe _ _).trans (inter_eq_right.2 hsub)
      have hconn : IsPreconnected Y := by
        rw [← IsInducing.subtypeVal.isPreconnected_image, hval']
        exact isPreconnected_range e.continuous
      have heq : connectedComponentIn (Canon.manifoldBoundary 3 (cut c)) x = Y := by
        refine Subset.antisymm ?_ (hconn.subset_connectedComponentIn hx hsubY)
        rw [connectedComponentIn_eq_image (hsubY hx)]
        rintro _ ⟨w, hw, rfl⟩
        exact IsClopen.connectedComponent_subset ⟨hY.preimage continuous_subtype_val, hopen⟩
          (x := (⟨x, hsubY hx⟩ : Canon.manifoldBoundary 3 (cut c))) hx hw
      rw [heq, hval']
    · rintro _ ⟨t, rfl⟩
      obtain ⟨u, hu⟩ := hΦ _ ⟨t, rfl⟩
      exact ⟨u, (range_comp val fun z => Φ (u, z)).trans (by rw [hu, ← hlev])⟩
  · exact absurd hq (hc.not_isPresentation_inv hXo hM hY
      ⟨⟨e (1, 0), hsub ⟨_, rfl⟩⟩, ⟨(1, 0), rfl⟩⟩ hsubY hopen q)

/-- Four annuli following each other round make one annulus closed up. -/
private theorem exists_fourLoop [T2Space X] {A P B Q : C(Circle × I, X)} (hA : Injective A)
    (hP : Injective P) (hB : Injective B) (hQ : Injective Q)
    (hAP : circleAt A 1 = circleAt P 0) (hPB : circleAt P 1 = circleAt B 0)
    (hBQ : circleAt B 1 = circleAt Q 0) (hQA : circleAt Q 1 = circleAt A 0)
    (hAB : Disjoint (range A) (range B)) (hPQ : Disjoint (range P) (range Q))
    (mAP : range A ∩ range P ⊆ circleAt A 1) (mBQ : range B ∩ range Q ⊆ circleAt B 1)
    (mAQ : range A ∩ range Q ⊆ circleAt A 0) (mBP : range B ∩ range P ⊆ circleAt P 1) :
    ∃ e : C(Circle × I, X), InjOn e {p | p.2 ≠ 1} ∧ (Injective fun z => e (z, 1)) ∧
      circleAt e 1 = circleAt e 0 ∧ range e = range A ∪ range P ∪ (range B ∪ range Q) ∧
      circlesOf A ⊆ circlesOf e ∧ circlesOf B ⊆ circlesOf e := by
  obtain ⟨e₁, he₁, he₁c, he₁0, he₁1, -, -, he₁i⟩ :=
    exists_concat hA hP hAP (mAP.trans subset_union_left)
  obtain ⟨e₂, he₂, he₂c, he₂0, he₂1, -, -, he₂i⟩ :=
    exists_concat hB hQ hBQ (mBQ.trans subset_union_left)
  have hmeet : range e₁ ∩ range e₂ ⊆ circleAt e₁ 1 ∪ circleAt e₁ 0 ∩ circleAt e₂ 1 := by
    rw [he₁, he₂, he₁1, he₁0, he₂1, hQA, inter_self]
    rintro y ⟨hy₁ | hy₁, hy₂ | hy₂⟩
    · exact absurd hy₂ (disjoint_left.1 hAB hy₁)
    · exact .inr (mAQ ⟨hy₁, hy₂⟩)
    · exact .inl (mBP ⟨hy₂, hy₁⟩)
    · exact absurd hy₂ (disjoint_left.1 hPQ hy₁)
  obtain ⟨e, he, hec, he0, he1, hei1, hei, -⟩ := exists_concat (he₁i mAP) (he₂i mBQ)
    (he₁1.trans (hPB.trans he₂0.symm)) hmeet
  exact ⟨e, hei, hei1, he1.trans (he₂1.trans (hQA.trans (he₁0.symm.trans he0.symm))),
    by rw [he, he₁, he₂], (subset_union_left.trans he₁c).trans (subset_union_left.trans hec),
    (subset_union_left.trans he₂c).trans (subset_union_right.trans hec)⟩

/-- Two annuli with the same ends make one annulus closed up. -/
private theorem exists_twoLoop [T2Space X] {A P : C(Circle × I, X)} (hA : Injective A)
    (hP : Injective P) (h0 : circleAt P 0 = circleAt A 0) (h1 : circleAt P 1 = circleAt A 1)
    (hmeet : range A ∩ range P ⊆ circleAt A 0 ∪ circleAt A 1) :
    ∃ e : C(Circle × I, X), InjOn e {p | p.2 ≠ 1} ∧ (Injective fun z => e (z, 1)) ∧
      circleAt e 1 = circleAt e 0 ∧ range e = range A ∪ range P ∧
      circlesOf A ⊆ circlesOf e := by
  obtain ⟨R, hR, -, hR0, hR1, hRi⟩ := exists_reverse P
  obtain ⟨e, he, hec, he0, he1, hei1, hei, -⟩ := exists_concat hA (hRi hP)
    (h1.symm.trans hR0.symm) (by rw [hR, hR1, h0, inter_self, union_comm]; exact hmeet)
  exact ⟨e, hei, hei1, he1.trans (hR1.trans (h0.trans he0.symm)), by rw [he, hR],
    subset_union_left.trans hec⟩

/-- A side of a band as an annulus. -/
private def sideAnnulus (hc : IsBand c) (r : ℝ) : C(Circle × I, X) :=
  ⟨fun p => c (p, r), hc.isOpenEmbedding.continuous.comp (by fun_prop)⟩

private theorem injective_sideAnnulus (hc : IsBand c) (r : ℝ) : Injective (sideAnnulus hc r) :=
  fun _ _ h => congrArg Prod.fst (hc.isOpenEmbedding.injective h)

private theorem disjoint_sideAnnulus (hc : IsBand c) :
    Disjoint (range (sideAnnulus hc 1)) (range (sideAnnulus hc (-1))) :=
  disjoint_left.2 fun y ⟨p, hp⟩ ⟨q, hq⟩ => by
    have := congrArg Prod.snd (hc.isOpenEmbedding.injective (hp.trans hq.symm))
    norm_num at this

/-- A side meets the boundary in its two ends only. -/
private theorem range_sideAnnulus_inter_subset (hc : IsBand c) (r : ℝ) {P : Set X}
    (hP : P ⊆ Canon.manifoldBoundary 3 X) :
    range (sideAnnulus hc r) ∩ P ⊆ corner c 0 r ∪ corner c 1 r := by
  rintro _ ⟨⟨⟨z, t⟩, rfl⟩, hy⟩
  rcases (hc.mem_boundary _).1 (hP hy) with rfl | rfl
  exacts [.inl ⟨z, rfl⟩, .inr ⟨z, rfl⟩]

/-- When each outer annulus joins the ends of one side, the two sides lie in two loops. -/
private theorem exists_loops_apart [T2Space X] (hc : IsBand c) {G H : C(Circle × I, X)}
    (hG : Injective G) (hH : Injective H) (hGH : Disjoint (range G) (range H))
    (hbd : range G ∪ range H ⊆ Canon.manifoldBoundary 3 X)
    (hG0 : circleAt G 0 = corner c 0 1) (g1 : circleAt G 1 = corner c 1 1)
    (h0 : circleAt H 0 = corner c 0 (-1)) (h1 : circleAt H 1 = corner c 1 (-1))
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ (e : C(Circle × I, X)) (W : Set X), InjOn e {p | p.2 ≠ 1} ∧
      (Injective fun z => e (z, 1)) ∧ circleAt e 1 = circleAt e 0 ∧ IsClosed W ∧
      Disjoint (range e) W ∧
      range e ∪ W = range G ∪ range H ∪ (side c 1 ∪ side c (-1)) ∧
      circlesOf (sideAnnulus hc s) ⊆ circlesOf e ∧
      ∀ s', (s' = 1 ∨ s' = -1) →
        circlesOf (sideAnnulus hc s') ⊆ circlesOf e ∨ side c s' ⊆ W := by
  set A := sideAnnulus hc
  have hA : ∀ r, Injective (A r) := injective_sideAnnulus hc
  have hAd : Disjoint (range (A 1)) (range (A (-1))) := disjoint_sideAnnulus hc
  have hmeet : ∀ {r : ℝ} {P : Set X}, P ⊆ range G ∪ range H →
      range (A r) ∩ P ⊆ corner c 0 r ∪ corner c 1 r := fun hP =>
    range_sideAnnulus_inter_subset hc _ (hP.trans hbd)
  have hno : ∀ {P Q : C(Circle × I, X)} {i : I} {y : X}, Disjoint (range P) (range Q) →
      y ∈ range Q → y ∈ circleAt P i → False := fun hd hy hy' =>
    disjoint_left.1 hd ((range_comp_subset_range _ _) hy') hy
  have hd' := hGH.symm
  obtain ⟨e₁, hi₁, hi₁1, he₁1, he₁, hc₁⟩ := exists_twoLoop (hA 1) hG hG0 g1
    (fun y hy => hmeet subset_union_left hy)
  obtain ⟨e₂, hi₂, hi₂1, he₂1, he₂, hc₂⟩ := exists_twoLoop (hA (-1)) hH h0 h1
    (fun y hy => hmeet subset_union_right hy)
  have hd : Disjoint (range e₁) (range e₂) := by
    rw [he₁, he₂, disjoint_union_left, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨hAd, disjoint_left.2 fun y hy hy' => ?_⟩,
      disjoint_left.2 fun y hy' hy => ?_, hGH⟩
    · exact (hmeet subset_union_right ⟨hy, hy'⟩).elim (fun h => hno hGH hy' (hG0.symm.subset h))
        fun h => hno hGH hy' (g1.symm.subset h)
    · exact (hmeet subset_union_left ⟨hy, hy'⟩).elim (fun h => hno hd' hy' (h0.symm.subset h))
        fun h => hno hd' hy' (h1.symm.subset h)
  have hall : range e₁ ∪ range e₂ = range G ∪ range H ∪ (side c 1 ∪ side c (-1)) := by
    rw [he₁, he₂]
    ext y
    simp only [mem_union, A, sideAnnulus, ContinuousMap.coe_mk]
    tauto
  rcases hs with rfl | rfl
  · refine ⟨e₁, range e₂, hi₁, hi₁1, he₁1, (isCompact_range e₂.continuous).isClosed, hd, hall,
      hc₁, ?_⟩
    rintro r (rfl | rfl)
    exacts [.inl hc₁, .inr (subset_union_left.trans he₂.ge)]
  · refine ⟨e₂, range e₁, hi₂, hi₂1, he₂1, (isCompact_range e₁.continuous).isClosed, hd.symm,
      (union_comm _ _).trans hall, hc₂, ?_⟩
    rintro r (rfl | rfl)
    exacts [.inr (subset_union_left.trans he₁.ge), .inl hc₂]

/-- The annuli at the rims and the sides are loops: the torus of each side. -/
private theorem exists_loops [T2Space X] (hc : IsBand c) {G H : C(Circle × I, X)}
    (hG : Injective G) (hH : Injective H) (hGH : Disjoint (range G) (range H))
    (hbd : range G ∪ range H ⊆ Canon.manifoldBoundary 3 X)
    (hG0 : circleAt G 0 = corner c 0 1)
    (hends : circleAt G 1 = corner c 0 (-1) ∧ circleAt H 0 = corner c 1 1 ∧
        circleAt H 1 = corner c 1 (-1) ∨
      circleAt G 1 = corner c 1 (-1) ∧ circleAt H 0 = corner c 1 1 ∧
        circleAt H 1 = corner c 0 (-1) ∨
      circleAt G 1 = corner c 1 1 ∧ circleAt H 0 = corner c 0 (-1) ∧
        circleAt H 1 = corner c 1 (-1))
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ (e : C(Circle × I, X)) (W : Set X), InjOn e {p | p.2 ≠ 1} ∧
      (Injective fun z => e (z, 1)) ∧ circleAt e 1 = circleAt e 0 ∧ IsClosed W ∧
      Disjoint (range e) W ∧
      range e ∪ W = range G ∪ range H ∪ (side c 1 ∪ side c (-1)) ∧
      circlesOf (sideAnnulus hc s) ⊆ circlesOf e ∧
      ∀ s', (s' = 1 ∨ s' = -1) →
        circlesOf (sideAnnulus hc s') ⊆ circlesOf e ∨ side c s' ⊆ W := by
  set A := sideAnnulus hc
  have hA : ∀ r, Injective (A r) := injective_sideAnnulus hc
  have hA0 : ∀ r, circleAt (A r) 0 = corner c 0 r := fun _ => rfl
  have hA1 : ∀ r, circleAt (A r) 1 = corner c 1 r := fun _ => rfl
  have hAd : Disjoint (range (A 1)) (range (A (-1))) := disjoint_sideAnnulus hc
  have hsub : ∀ {P : C(Circle × I, X)} {i : I}, circleAt P i ⊆ range P := fun {P i} =>
    range_subset_iff.2 fun z => ⟨(z, i), rfl⟩
  have hmeet : ∀ {r : ℝ} {P : Set X}, P ⊆ range G ∪ range H →
      range (A r) ∩ P ⊆ corner c 0 r ∪ corner c 1 r := fun hP =>
    range_sideAnnulus_inter_subset hc _ (hP.trans hbd)
  -- an end in one outer annulus is not in the other
  have hno : ∀ {P Q : C(Circle × I, X)} {i : I} {y : X}, Disjoint (range P) (range Q) →
      y ∈ range Q → y ∈ circleAt P i → False := fun hd hy hy' =>
    disjoint_left.1 hd (hsub hy') hy
  have hd' := hGH.symm
  rcases hends with ⟨g1, h0, h1⟩ | ⟨g1, h0, h1⟩ | ⟨g1, h0, h1⟩
  · obtain ⟨Gr, hGr, -, hGr0, hGr1, hGri⟩ := exists_reverse G
    obtain ⟨B, hBr, hBc, hB0, hB1, hBi⟩ := exists_reverse (A (-1))
    obtain ⟨e, he, he', hee, her, hcA, hcB⟩ := exists_fourLoop (hA 1) hH (hBi (hA _)) (hGri hG)
      ((hA1 1).trans h0.symm) (h1.trans ((hA1 _).symm.trans hB0.symm))
      (hB1.trans ((hA0 _).trans (g1.symm.trans hGr0.symm))) (hGr1.trans hG0)
      (hBr ▸ hAd) (hGr ▸ hd')
      (fun y hy => (hmeet subset_union_right hy).resolve_left fun h =>
        hno hGH hy.2 (hG0.symm.subset h))
      (by rw [hBr, hGr, hB1, hA0]
          exact fun y hy => (hmeet subset_union_left hy).resolve_right fun h =>
            hno hd' hy.2 (h1.symm.subset h))
      (by rw [hGr, hA0]
          exact fun y hy => (hmeet subset_union_left hy).resolve_right fun h =>
            hno hd' hy.2 (h0.symm.subset h))
      (by rw [hBr, h1]
          exact fun y hy => (hmeet subset_union_right hy).resolve_left fun h =>
            hno hGH hy.2 (g1.symm.subset h))
    rw [hBr, hGr] at her
    rw [hBc] at hcB
    have hc' : ∀ r, r = 1 ∨ r = -1 → circlesOf (A r) ⊆ circlesOf e := by
      rintro r (rfl | rfl) <;> assumption
    refine ⟨e, ∅, he, he', hee, isClosed_empty, disjoint_empty _, ?_, hc' s hs,
      fun r hr => .inl (hc' r hr)⟩
    rw [her, union_empty]
    ext y
    simp only [mem_union, A, sideAnnulus, ContinuousMap.coe_mk]
    tauto
  · obtain ⟨Gr, hGr, -, hGr0, hGr1, hGri⟩ := exists_reverse G
    obtain ⟨e, he, he', hee, her, hcA, hcB⟩ := exists_fourLoop (hA 1) hH (hA (-1)) (hGri hG)
      ((hA1 1).trans h0.symm) (h1.trans (hA0 _).symm)
      ((hA1 _).trans (g1.symm.trans hGr0.symm)) (hGr1.trans hG0) hAd (hGr ▸ hd')
      (fun y hy => (hmeet subset_union_right hy).resolve_left fun h =>
        hno hGH hy.2 (hG0.symm.subset h))
      (by rw [hGr, hA1]
          exact fun y hy => (hmeet subset_union_left hy).resolve_left fun h =>
            hno hd' hy.2 (h1.symm.subset h))
      (by rw [hGr, hA0]
          exact fun y hy => (hmeet subset_union_left hy).resolve_right fun h =>
            hno hd' hy.2 (h0.symm.subset h))
      (by rw [h1]
          exact fun y hy => (hmeet subset_union_right hy).resolve_right fun h =>
            hno hGH hy.2 (g1.symm.subset h))
    rw [hGr] at her
    have hc' : ∀ r, r = 1 ∨ r = -1 → circlesOf (A r) ⊆ circlesOf e := by
      rintro r (rfl | rfl) <;> assumption
    refine ⟨e, ∅, he, he', hee, isClosed_empty, disjoint_empty _, ?_, hc' s hs,
      fun r hr => .inl (hc' r hr)⟩
    rw [her, union_empty]
    ext y
    simp only [mem_union, A, sideAnnulus, ContinuousMap.coe_mk]
    tauto
  · exact exists_loops_apart hc hG hH hGH hbd hG0 g1 h0 h1 hs

/-- **The boundary tori at the sides.**  After the boundary tori at the rims are cut into two
annuli, the boundary component of the cut manifold at each side is a torus, in coordinates in
which the circles of the band lying in it are circles `{u} × S¹`. -/
theorem exists_sideTori [CompactSpace X] (hc : IsBand c)
    (hXo : Manifold3.IsOrientableManifold X) (hM : Canon.IsTopologicalManifoldWithBoundary 3 X)
    {G H : C(Circle × I, X)} (hG : Injective G) (hH : Injective H)
    (hGH : Disjoint (range G) (range H)) (hU : range G ∪ range H = rimTori c ∩ cut c)
    (hG0 : circleAt G 0 = corner c 0 1)
    (hends : circleAt G 1 = corner c 0 (-1) ∧ circleAt H 0 = corner c 1 1 ∧
        circleAt H 1 = corner c 1 (-1) ∨
      circleAt G 1 = corner c 1 (-1) ∧ circleAt H 0 = corner c 1 1 ∧
        circleAt H 1 = corner c 0 (-1) ∨
      circleAt G 1 = corner c 1 1 ∧ circleAt H 0 = corner c 0 (-1) ∧
        circleAt H 1 = corner c 1 (-1))
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ Φ : C(Circle × Circle, X), Injective Φ ∧ range Φ ⊆ cut c ∧ side c s ⊆ range Φ ∧
      (∀ x : cut c, (x : X) ∈ range Φ →
        range Φ = Subtype.val '' connectedComponentIn (Canon.manifoldBoundary 3 (cut c)) x) ∧
      ∀ t s', (s' = 1 ∨ s' = -1) → (corner c t s' ∩ range Φ).Nonempty →
        ∃ u, (range fun z => Φ (u, z)) = corner c t s' := by
  have := hM.t2Space
  have hrim : ∀ {y : X}, y ∈ rimTori c → y ∈ Canon.manifoldBoundary 3 X := fun hy =>
    hy.elim (connectedComponentIn_subset _ _ ·) (connectedComponentIn_subset _ _ ·)
  obtain ⟨e, W', hi, hi1, hend, hW', hd, hall, hmine, hside⟩ :=
    exists_loops hc hG hH hGH (fun y hy => hrim (hU.subset hy).1) hG0 hends hs
  set A := range G ∪ range H ∪ (side c 1 ∪ side c (-1))
  have hAcut : A ⊆ cut c := union_subset (fun y hy => (hU.subset hy).2)
    (union_subset (hc.side_subset_cut (by simp)) (hc.side_subset_cut (by simp)))
  have hsub : range e ⊆ A := hall ▸ subset_union_left
  -- the rest of the boundary
  have hB := hM.isClosedTopologicalManifold_boundary (m := 1)
  have : LocallyPathConnectedSpace (Canon.manifoldBoundary 3 X) :=
    hB.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have hb0 : ∀ i : I, i = 0 ∨ i = 1 → c ((1, i), 0) ∈ Canon.manifoldBoundary 3 X :=
    fun i hi => (hc.mem_boundary _).2 hi
  set W : Set X := Canon.manifoldBoundary 3 X \ rimTori c
  have hW : IsClosed W := by
    have hW' : W = Subtype.val '' ((connectedComponent
        (⟨_, hb0 0 (.inl rfl)⟩ : Canon.manifoldBoundary 3 X) ∪ connectedComponent
          (⟨_, hb0 1 (.inr rfl)⟩ : Canon.manifoldBoundary 3 X))ᶜ) := by
      simp only [W, rimTori, connectedComponentIn_eq_image (hb0 0 (.inl rfl)),
        connectedComponentIn_eq_image (hb0 1 (.inr rfl)), compl_eq_univ_sdiff,
        image_sdiff Subtype.val_injective, image_univ, Subtype.range_coe, image_union]
    rw [hW']
    exact Canon.isClosed_manifoldBoundary.isClosedEmbedding_subtypeVal.isClosedMap _
      (isOpen_connectedComponent.union isOpen_connectedComponent).isClosed_compl
  have hAW : Disjoint A W := by
    refine disjoint_left.2 fun y hy hyW => ?_
    rcases hy with h | h
    · exact hyW.2 (hU.subset h).1
    obtain ⟨r, ⟨z, t⟩, rfl⟩ : ∃ r, y ∈ side c r := h.elim (⟨_, ·⟩) (⟨_, ·⟩)
    have ht : t = 0 ∨ t = 1 := (hc.mem_boundary _).1 hyW.1
    have hp : IsPreconnected (range fun w : Circle × ℝ => c ((w.1, t), w.2)) :=
      isPreconnected_range (hc.isOpenEmbedding.continuous.comp (by fun_prop))
    have hcomp := hp.subset_connectedComponentIn (show c ((1, t), 0) ∈ _ from ⟨(1, 0), rfl⟩)
      (range_subset_iff.2 fun w => (hc.mem_boundary _).2 ht) ⟨(z, r), rfl⟩
    refine hyW.2 ?_
    rcases ht with rfl | rfl
    exacts [.inl hcomp, .inr hcomp]
  have hcov : ∀ x : cut c, x ∈ Canon.manifoldBoundary 3 (cut c) → (x : X) ∈ A ∪ W := fun x hx => by
    rcases (hc.mem_boundary_cut_iff hM).1 hx with h | ⟨⟨p, t⟩, ht, hq⟩
    · by_cases hr : (x : X) ∈ rimTori c
      · exact .inl (.inl (hU.symm.subset ⟨hr, x.2⟩))
      · exact .inr ⟨h, hr⟩
    · rcases (abs_eq zero_le_one).1 (show |t| = 1 from ht) with rfl | rfl
      exacts [.inl (.inr (.inl ⟨p, hq⟩)), .inl (.inr (.inr ⟨p, hq⟩))]
  have hbdry : ∀ x : cut c, (x : X) ∈ A → x ∈ Canon.manifoldBoundary 3 (cut c) := fun x hx =>
    (hc.mem_boundary_cut_iff hM).2 (by
      rcases hx with h | ⟨p, hp⟩ | ⟨p, hp⟩
      · exact .inl (hrim (hU.subset h).1)
      · exact .inr ⟨(p, 1), by norm_num, hp⟩
      · exact .inr ⟨(p, -1), by norm_num, hp⟩)
  obtain ⟨Φ, hΦi, hΦr, hΦc, hΦl⟩ := exists_torus_of_loop hc hXo hM e hi hi1 hend
    (hsub.trans hAcut) (fun x hx => hbdry x (hsub hx)) (hW'.union hW)
    (disjoint_union_right.2 ⟨hd, hAW.mono_left hsub⟩) fun x hx => by
      rcases hcov x hx with h | h
      · exact (hall.symm.subset h).imp id .inl
      · exact .inr (.inr h)
  refine ⟨Φ, hΦi, hΦr ▸ hsub.trans hAcut, ?_, fun x hx => hΦr ▸ hΦc x (hΦr ▸ hx),
    fun t s' hs' hne => ?_⟩
  · rintro _ ⟨⟨z, t⟩, rfl⟩
    obtain ⟨t', ht'⟩ := hmine ⟨t, rfl⟩
    rw [hΦr]
    obtain ⟨w, hw⟩ := ht'.symm.subset ⟨z, rfl⟩
    exact ⟨(w, t'), hw⟩
  · rcases hside s' hs' with h | h
    · exact hΦl _ (h ⟨t, rfl⟩)
    · obtain ⟨y, ⟨z, rfl⟩, hy⟩ := hne
      exact absurd (h ⟨(z, t), rfl⟩) (disjoint_left.1 hd (hΦr ▸ hy))

end NormalSurfaces.AnnulusCut
