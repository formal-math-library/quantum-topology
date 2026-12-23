/-
Labels of one colour are joined by the bands.
-/
import Canon.Lemmas.LowDimensionalTopology.EdgeSlides
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Blueprint

/-!
# Labels of one colour are linked

When each colour of a built manifold is connected, two labels of one colour are linked by the
pairs: the points of the boundary that are read at linked labels, with the rims of their bands,
make a closed and open part of the colour.

## Main results

* `LowDimensionalTopology.Blueprint.IsBuilt.linked`.
-/

open Set Topology Function
open Canon (manifoldBoundary IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology.Blueprint

variable {X K V ι : Type} [TopologicalSpace X] [TopologicalSpace K] [Finite V] [Finite ι]
  {P : Blueprint K V ι} {hX : IsTopologicalManifoldWithBoundary 3 X}
  {O : AlgebraicTopology.singularChain (Canon.manifoldInterior 3 X) 3 →
    Canon.manifoldInterior 3 X → Prop} {col : ι → Set X}

open EdgeSlides (Linked)

/-- **Labels of one connected colour are linked.** -/
theorem IsBuilt.linked (hP : P.IsProper) (hc : IsBoundaryColouring col)
    (hcon : ∀ j, IsPreconnected (col j)) (h : P.IsBuilt hX O col) {a b : V}
    (hab : P.colour a = P.colour b) : Linked P.edges a b := by
  obtain ⟨D, φ, g, -, hcol, hedges, hends⟩ := h
  have := hP.compactSpace
  have := hX.t2Space
  have hcd := D.isBoundaryColouring_coreColour hX hc
  have huniq : ∀ {v w : V} {x : K}, x ∈ P.vert v → x ∈ P.vert w → v = w := fun {v w x} hv hw =>
    by_contra fun hne => disjoint_left.1 (hP.isColouring.disjoint hne) hv hw
  -- a label that reads the boundary of the manifold reads its colour
  have hread : ∀ {v : V} {x : K}, x ∈ P.vert v → (φ x : X) ∈ manifoldBoundary 3 X →
      (φ x : X) ∈ col (P.colour v) := by
    intro v x hv hb
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hc.iUnion_eq.ge hb)
    have e : j = P.colour v := by_contra fun hne =>
      disjoint_left.1 (hcd.disjoint hne) (Or.inl hj) (hcol v (mem_image_of_mem φ hv))
    exact e ▸ hj
  -- an end reads its label, and the rims are in the colour of the label
  have hend : ∀ (p : Fin D.num × CylinderPush.Disc × ℝ) (x : K), |p.2.2| = 1 → D.band p = φ x →
      ∀ v, x ∈ P.vert v → v = (g p.1).1 ∨ v = (g p.1).2 := by
    rintro ⟨i, z, t⟩ x ht e v hv
    rcases (abs_eq zero_le_one).1 ht with ht | ht
    all_goals simp only at ht; subst ht
    · obtain ⟨y, hy, hy'⟩ := hends i z true
      refine Or.inl (huniq hv ?_)
      rw [if_pos rfl] at hy hy'
      rwa [φ.injective (Subtype.ext (hy'.trans e))] at hy
    · obtain ⟨y, hy, hy'⟩ := hends i z false
      refine Or.inr (huniq hv ?_)
      simp only [Bool.false_eq_true, if_false] at hy hy'
      rwa [φ.injective (Subtype.ext (hy'.trans e))] at hy
  have hrim : ∀ i, D.band (i, DiscSystem.rimPoint, 0) ∈ col (P.colour (g i).1) := by
    intro i
    obtain ⟨x, hx, e⟩ := hends i DiscSystem.rimPoint true
    rw [if_pos rfl] at hx e
    have hr : ‖(DiscSystem.rimPoint : ℂ)‖ = 1 := by simp [DiscSystem.rimPoint]
    have h1 := hread hx (e ▸ (D.band_mem_boundary _).2 hr)
    rw [e] at h1
    exact (D.band_mem_iff hc (p := (i, DiscSystem.rimPoint, 1)) hr).1 h1
  -- the points read at the labels linked to `a`, and at the others
  let S : (V → Prop) → Set X := fun p =>
    (⋃ v : {v // p v}, (fun x => (φ x : X)) '' P.vert v.1) ∪
      ⋃ i : {i : Fin D.num // p (g i).1}, D.band '' ({i.1} ×ˢ (univ ×ˢ Icc (-1) 1))
  have hS : ∀ p, IsClosed (S p) := fun p =>
    (isClosed_iUnion_of_finite fun v =>
      (((hP.isColouring.isClosed (Subtype.val v)).isCompact).image
        (continuous_subtype_val.comp φ.continuous)).isClosed).union
      (isClosed_iUnion_of_finite fun i => ((isCompact_singleton.prod
        (isCompact_univ.prod isCompact_Icc)).image D.isOpenEmbedding.continuous).isClosed)
  let c := P.colour a
  let p : V → Prop := fun v => P.colour v = c ∧ Linked P.edges a v
  let q : V → Prop := fun v => P.colour v = c ∧ ¬ Linked P.edges a v
  have hpq : ∀ i, (p (g i).1 → p (g i).2) ∧ (p (g i).2 → p (g i).1) := fun i => by
    have hm : g i ∈ P.edges := hedges ▸ Multiset.mem_map_of_mem g (Finset.mem_univ i)
    have hr : Linked P.edges (g i).1 (g i).2 := Relation.EqvGen.rel _ _ hm
    exact ⟨fun h => ⟨(hP.colour_eq _ hm).symm.trans h.1, h.2.trans hr⟩,
      fun h => ⟨(hP.colour_eq _ hm).trans h.1, h.2.trans hr.symm⟩⟩
  have hcover : col c ⊆ S p ∪ S q := fun y hy => by
    have hb : y ∈ manifoldBoundary 3 X := hc.iUnion_eq.le (mem_iUnion.2 ⟨c, hy⟩)
    by_cases hyc : y ∈ D.core
    · obtain ⟨v, hv⟩ := mem_iUnion.1 (hP.isColouring.iUnion_eq.ge (show φ.symm ⟨y, hyc⟩ ∈
          manifoldBoundary 3 K from by
        rw [← Canon.image_manifoldBoundary φ.symm]
        exact mem_image_of_mem _ ((D.mem_manifoldBoundary_core_iff hX).2 (Or.inl hb))))
      have hyv : (φ (φ.symm ⟨y, hyc⟩) : X) = y := by simp
      have hvc : P.colour v = c := by_contra fun hne => disjoint_left.1 (hc.disjoint hne)
        (hread hv (hyv.symm ▸ hb)) (hyv.symm ▸ hy)
      by_cases hl : Linked P.edges a v
      · exact Or.inl (Or.inl (mem_iUnion.2 ⟨⟨v, hvc, hl⟩, _, hv, hyv⟩))
      · exact Or.inr (Or.inl (mem_iUnion.2 ⟨⟨v, hvc, hl⟩, _, hv, hyv⟩))
    · obtain ⟨⟨i, z, t⟩, ht, rfl⟩ := not_not.1 hyc
      have hz := (D.band_mem_boundary _).1 hb
      have hbase : D.base i ∈ col c := (D.band_mem_iff hc hz).1 hy
      have hvc : P.colour (g i).1 = c :=
        by_contra fun hne => disjoint_left.1 (hc.disjoint hne) (hrim i) hbase
      have hI : (i, z, t) ∈ ({i} : Set (Fin D.num)) ×ˢ ((univ : Set CylinderPush.Disc) ×ˢ
          Icc (-1 : ℝ) 1) :=
        ⟨rfl, trivial, abs_le.1 (le_of_lt (show |t| < 1 from ht))⟩
      by_cases hl : Linked P.edges a (g i).1
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨⟨i, hvc, hl⟩, _, hI, rfl⟩))
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨i, hvc, hl⟩, _, hI, rfl⟩))
  have hsplit : ∀ {y}, y ∈ S p → y ∈ S q → False := by
    intro y hy hy'
    have key : ∀ {v : V} {x : K} {i : Fin D.num} {z : CylinderPush.Disc} {t : ℝ},
        x ∈ P.vert v → t ∈ Icc (-1 : ℝ) 1 → D.band (i, z, t) = φ x → v = (g i).1 ∨ v = (g i).2 :=
      fun {v x i z t} hv ht e => hend _ x ((abs_le.2 ht).antisymm
        (D.band_mem_core_iff.1 (e ▸ (φ x).2))) e v hv
    rcases hy with hy | hy <;> rcases hy' with hy' | hy' <;>
      obtain ⟨v, hy⟩ := mem_iUnion.1 hy <;> obtain ⟨w, hy'⟩ := mem_iUnion.1 hy'
    · obtain ⟨x, hx, e⟩ := hy
      obtain ⟨x', hx', e'⟩ := hy'
      have e'' : x = x' := φ.injective (Subtype.ext (e.trans e'.symm))
      subst e''
      exact w.2.2 (huniq hx hx' ▸ v.2.2)
    · obtain ⟨x, hx, e⟩ := hy
      obtain ⟨⟨i, z, t⟩, ⟨hi, -, ht⟩, e'⟩ := hy'
      obtain rfl : i = w.1 := hi
      rcases key hx ht (e'.trans e.symm) with h | h
      · exact w.2.2 (h ▸ v.2.2)
      · exact w.2.2 ((hpq _).2 (h ▸ v.2)).2
    · obtain ⟨x, hx, e⟩ := hy'
      obtain ⟨⟨i, z, t⟩, ⟨hi, -, ht⟩, e'⟩ := hy
      obtain rfl : i = v.1 := hi
      rcases key hx ht (e'.trans e.symm) with h | h
      · exact w.2.2 (h ▸ v.2.2)
      · exact w.2.2 (h ▸ ((hpq _).1 v.2).2)
    · obtain ⟨⟨i, z, t⟩, ⟨hi, -, -⟩, e⟩ := hy
      obtain ⟨⟨i', z', t'⟩, ⟨hi', -, -⟩, e'⟩ := hy'
      obtain rfl : i = v.1 := hi
      obtain rfl : i' = w.1 := hi'
      have hvw : v.1 = w.1 := congrArg Prod.fst (D.isOpenEmbedding.injective (e.trans e'.symm))
      exact w.2.2 (hvw ▸ v.2.2)
  -- each label has a point of its colour
  have hpoint : ∀ v, ∃ x ∈ P.vert v, (φ x : X) ∈ col (P.colour v) := by
    intro v
    obtain ⟨x, hx⟩ := (hP.isConnected v).nonempty
    have hb : φ x ∈ manifoldBoundary 3 D.core := by
      rw [← Canon.image_manifoldBoundary φ]
      exact mem_image_of_mem _ (hP.isColouring.iUnion_eq.le (mem_iUnion.2 ⟨v, hx⟩))
    rcases (D.mem_manifoldBoundary_core_iff hX).1 hb with hb | ⟨⟨i, z, t⟩, ht, e⟩
    · exact ⟨x, hx, hread hx hb⟩
    · have hr : ‖(DiscSystem.rimPoint : ℂ)‖ = 1 := by simp [DiscSystem.rimPoint]
      rcases hend _ x ht e v hx with rfl | rfl
      · obtain ⟨y, hy, e'⟩ := hends i DiscSystem.rimPoint true
        rw [if_pos rfl] at hy e'
        exact ⟨y, hy, hread hy (e' ▸ (D.band_mem_boundary _).2 hr)⟩
      · obtain ⟨y, hy, e'⟩ := hends i DiscSystem.rimPoint false
        simp only [Bool.false_eq_true, if_false] at hy e'
        exact ⟨y, hy, hread hy (e' ▸ (D.band_mem_boundary _).2 hr)⟩
  by_contra hl
  obtain ⟨x, hx, hxc⟩ := hpoint a
  obtain ⟨x', hx', hxc'⟩ := hpoint b
  have hq : q b := ⟨hab.symm, hl⟩
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 (hcon c) (S p) (S q) (hS p) (hS q) hcover
    ⟨_, hxc, Or.inl (mem_iUnion.2 ⟨⟨a, rfl, .refl a⟩, x, hx, rfl⟩)⟩
    ⟨_, show _ ∈ col (P.colour a) from hab ▸ hxc', Or.inl (mem_iUnion.2 ⟨⟨b, hq⟩, x', hx', rfl⟩)⟩
  exact hsplit hy hy'

end LowDimensionalTopology.Blueprint
