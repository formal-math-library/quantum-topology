/-
The datum of a cylinder.
-/
import Canon.Bordism.OpenClosed.Cylinder
import Canon.Lemmas.OpenClosedTFT.Data.Word
import Canon.Lemmas.OpenClosedTFT.Data.Euler
import Canon.Lemmas.OpenClosedTFT.Marked.Datum
import Canon.Lemmas.OpenClosedTFT.Marked.GluingBoundary
import Canon.Lemmas.OpenClosedTFT.Marked.Pieces
import Canon.Lemmas.Bordism.EulerCharExamples

/-!
# The datum of a cylinder

The components of the cylinder over a curve are the products of the interval with its pieces:
annuli and strips.  The free boundary is the product with the end points, an arc from the last
point of an interval at either end to the first point of its copy at the other end.

## Main results

* `OpenClosedTFT.CurvePieces.exists_componentsEquiv`: the pieces are the components.
* `OpenClosedTFT.CurvePieces.mem_boundary_iff`: the end points are those of the intervals.
* `OpenClosedTFT.MarkedSurface.hasDatum_cylinder`: the datum of the cylinder.
-/

open Set Function Equiv.Perm
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedTFT

variable {X : CompactOrientedCurve} {γ α : Type} (P : CurvePieces X.orientation γ α)

/-- The pieces of a curve are its components. -/
theorem CurvePieces.exists_componentsEquiv :
    ∃ π : γ ⊕ α ≃ ConnectedComponents X.carrier,
      (∀ c, ConnectedComponents.mk ⁻¹' {π (.inl c)} = range (P.circle c)) ∧
      ∀ a, ConnectedComponents.mk ⁻¹' {π (.inr a)} = range (P.interval a) := by
  have : CompactSpace (Manifold.OverHalfSpace 1 Circle) :=
    (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).toHomeomorph.compactSpace
  have : PreconnectedSpace (Manifold.OverHalfSpace 1 Circle) :=
    (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).surjective.denseRange.preconnectedSpace
      (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).continuous
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  let z₀ : Manifold.OverHalfSpace 1 Circle := Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1
  have key : ∀ {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 1) Z]
      [CompactSpace Z] [PreconnectedSpace Z] {f : Z → X.carrier},
      IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ f → ∀ z, ConnectedComponents.mk ⁻¹'
        {ConnectedComponents.mk (f z)} = range f := by
    intro Z _ _ _ _ f hf z
    rw [connectedComponents_preimage_singleton]
    refine Subset.antisymm (IsClopen.connectedComponent_subset
      ⟨(isCompact_range hf.contMDiff.continuous).isClosed,
        hf.isLocalHomeomorph.isOpenMap.isOpen_range⟩ ⟨z, rfl⟩) ?_
    exact (isPreconnected_range hf.contMDiff.continuous).subset_connectedComponent ⟨z, rfl⟩
  let pt : γ ⊕ α → X.carrier := Sum.elim (fun c => P.circle c z₀) fun a => P.interval a 0
  let R : γ ⊕ α → Set X.carrier :=
    Sum.elim (fun c => range (P.circle c)) fun a => range (P.interval a)
  have hR : ∀ i, ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (pt i)} = R i := by
    rintro (c | a)
    · exact key (P.isLocalDiffeomorph_circle c) z₀
    · exact key (P.isLocalDiffeomorph_interval a) 0
  have hd : Pairwise fun i j => Disjoint (R i) (R j) := by
    rintro (c | a) (c' | a') h
    · exact P.disjoint_circle fun e => h (congrArg _ e)
    · exact P.disjoint_circle_interval c a'
    · exact (P.disjoint_circle_interval c' a).symm
    · exact P.disjoint_interval fun e => h (congrArg _ e)
  refine ⟨Equiv.ofBijective (fun i => ConnectedComponents.mk (pt i)) ⟨fun i j h => ?_, fun k => ?_⟩,
    fun c => hR (.inl c), fun a => hR (.inr a)⟩
  · by_contra hne
    exact Set.disjoint_left.1 (hd hne) (show pt i ∈ R i by rw [← hR i]; exact rfl)
      (show pt i ∈ R j by rw [← hR j]; exact h)
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
    obtain ⟨i, hi⟩ : ∃ i, x ∈ R i := by
      rcases P.cover x with ⟨c, hc⟩ | ⟨a, ha⟩
      · exact ⟨.inl c, hc⟩
      · exact ⟨.inr a, ha⟩
    rw [← hR i] at hi
    exact ⟨i, hi.symm⟩

/-- The end points of a curve are the end points of its intervals. -/
theorem CurvePieces.mem_boundary_iff (x : X.carrier) :
    x ∈ (𝓡∂ 1).boundary X.carrier ↔
      ∃ a, P.interval a 0 = x ∨ P.interval a 1 = x := by
  constructor
  · intro hx
    obtain ⟨a, s, hs, rfl⟩ := MarkedSurface.exists_interval_eq_of_mem_boundary P hx
    rcases hs with h | h
    · exact ⟨a, Or.inl (congrArg _ (Subtype.ext h.symm))⟩
    · exact ⟨a, Or.inr (congrArg _ (Subtype.ext h.symm))⟩
  · rintro ⟨a, rfl | rfl⟩ <;>
      refine ((P.isLocalDiffeomorph_interval a _).isBoundaryPoint_iff (by simp)).1 ?_ <;>
      show _ ∈ (𝓡∂ 1).boundary _ <;> rw [boundary_Icc]
    · exact Or.inl rfl
    · exact Or.inr rfl

namespace MarkedSurface

/-- The Euler characteristic of the product of the interval with a space is that of the space. -/
theorem eulerCharacteristic_icc_prod (Y : Type) [TopologicalSpace Y] :
    AlgebraicTopology.eulerCharacteristic (Icc (0 : ℝ) 1 × Y) =
      AlgebraicTopology.eulerCharacteristic Y := by
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨h⟩ := ContractibleSpace.hequiv_unit (Icc (0 : ℝ) 1)
  exact AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv
    ((h.prodCongr (ContinuousMap.HomotopyEquiv.refl Y)).trans
      (Homeomorph.punitProd Y).toHomotopyEquiv)

/-- The incoming end of the cylinder. -/
theorem cylinder_inEnd (x : X.carrier) :
    (OpenClosedBordism.cylinder X).inEnd x = ((0 : Icc (0 : ℝ) 1), x) :=
  Prod.ext (Subtype.ext ((BordismB.cylinderInCollar_fst_eq_zero_iff _).2
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl

/-- The outgoing end of the cylinder. -/
theorem cylinder_outEnd (x : X.carrier) :
    (OpenClosedBordism.cylinder X).outEnd x = ((1 : Icc (0 : ℝ) 1), x) :=
  Prod.ext (Subtype.ext ((BordismB.cylinderOutCollar_fst_eq_one_iff _).2
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl

/-- The free boundary of the cylinder is the product with the end points. -/
theorem cylinder_freeBoundary :
    (OpenClosedBordism.cylinder X).freeBoundary = univ ×ˢ (𝓡∂ 1).boundary X.carrier := by
  ext ⟨t, x⟩
  have hb : (t, x) ∈ Manifold.quarterPlane.boundary (OpenClosedBordism.cylinder X).carrier ↔
      x ∈ (𝓡∂ 1).boundary X.carrier ∨ (t = 0 ∨ t = 1) := by
    show (t, x) ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc (0 : ℝ) 1 × X.carrier) ↔ _
    rw [ModelWithCorners.boundary_prod, boundary_Icc]
    exact ⟨fun h => h.elim (fun h => Or.inl h.2) fun h => Or.inr h.1,
      fun h => h.elim (fun h => Or.inl ⟨trivial, h⟩) fun h => Or.inr ⟨h, trivial⟩⟩
  refine (and_congr hb Iff.rfl).trans ⟨fun ⟨h, hn⟩ => ⟨trivial, ?_⟩, fun h => ⟨Or.inl h.2, ?_⟩⟩
  · rcases h with h | h
    · exact h
    · by_contra hx
      have hi : x ∈ (𝓡∂ 1).interior X.carrier :=
        ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint x).2 hx
      rcases h with rfl | rfl
      · exact hn (Or.inl ⟨x, hi, cylinder_inEnd x⟩)
      · exact hn (Or.inr ⟨x, hi, cylinder_outEnd x⟩)
  · rintro (⟨y, hy, e⟩ | ⟨y, hy, e⟩) <;>
    · obtain rfl : y = x := congrArg Prod.snd e
      exact ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint y).1 hy h.2

/-- **The datum of the cylinder.**  The cylinder over a curve has a component for every piece,
annuli and strips without windows, an interval and its copy following each other. -/
theorem hasDatum_cylinder [Finite γ] [Finite α] :
    (ofBordism (OpenClosedBordism.cylinder X) P P.reverse).HasDatum
      (SurfaceDatum.cylinderDatum (Equiv.refl γ) (Equiv.refl α)) := by
  obtain ⟨π, hπc, hπa⟩ := P.exists_componentsEquiv
  set M := ofBordism (OpenClosedBordism.cylinder X) P P.reverse with hM
  have hfree : M.free = univ ×ˢ (𝓡∂ 1).boundary X.carrier :=
    (free_ofBordism _ _ _).trans cylinder_freeBoundary
  have hflip0 : BordismB.intervalFlip 0 = 1 :=
    Subtype.ext (by rw [BordismB.coe_intervalFlip]; simp)
  have hflip1 : BordismB.intervalFlip 1 = 0 :=
    Subtype.ext (by rw [BordismB.coe_intervalFlip]; simp)
  -- the components
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hsnd : Bijective (continuous_snd : Continuous (Prod.snd : Icc (0 : ℝ) 1 × X.carrier → _)
      ).connectedComponentsMap := by
    refine ⟨fun k k' h => ?_, fun k => ?_⟩
    · obtain ⟨⟨t, x⟩, rfl⟩ := ConnectedComponents.surjective_coe k
      obtain ⟨⟨t', x'⟩, rfl⟩ := ConnectedComponents.surjective_coe k'
      have hx : x' ∈ connectedComponent x :=
        ConnectedComponents.coe_eq_coe'.1 (show ConnectedComponents.mk x' = _ from h.symm)
      exact (ConnectedComponents.coe_eq_coe'.2
        ((isPreconnected_univ.prod isPreconnected_connectedComponent).subset_connectedComponent
          (show (t, x) ∈ (univ : Set (Icc (0 : ℝ) 1)) ×ˢ connectedComponent x from
            ⟨trivial, mem_connectedComponent⟩) ⟨trivial, hx⟩)).symm
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
      exact ⟨ConnectedComponents.mk (0, x), rfl⟩
  let e : γ ⊕ α ≃ ConnectedComponents M.carrier := π.trans (Equiv.ofBijective _ hsnd).symm
  have hemk : ∀ (i : γ ⊕ α) (w : Icc (0 : ℝ) 1 × X.carrier),
      ConnectedComponents.mk w.2 = π i →
        (ConnectedComponents.mk w : ConnectedComponents M.carrier) = e i := fun i w h =>
    (Equiv.ofBijective _ hsnd).eq_symm_apply.2 h
  have hec : ∀ i, M.component (e i) =
      (Prod.snd : Icc (0 : ℝ) 1 × X.carrier → _) ⁻¹' (ConnectedComponents.mk ⁻¹' {π i}) := fun i =>
    Set.ext fun w => (Equiv.ofBijective _ hsnd).eq_symm_apply
  -- the free boundary
  have : Finite ((𝓡∂ 1).boundary X.carrier) := by
    refine Finite.of_surjective (fun p : α × Bool => (⟨P.interval p.1 (bif p.2 then 1 else 0),
      (P.mem_boundary_iff _).2 ⟨p.1, by cases p.2 <;> simp⟩⟩ : (𝓡∂ 1).boundary X.carrier)) ?_
    rintro ⟨x, hx⟩
    obtain ⟨a, h | h⟩ := (P.mem_boundary_iff x).1 hx
    · exact ⟨(a, false), Subtype.ext h⟩
    · exact ⟨(a, true), Subtype.ext h⟩
  have hmk : ∀ w w' : M.free, ConnectedComponents.mk w = ConnectedComponents.mk w' ↔
      w.1.2 = w'.1.2 := by
    intro w w'
    have hmem : ∀ v : M.free, v.1.2 ∈ (𝓡∂ 1).boundary X.carrier := fun v =>
      ((Set.ext_iff.1 hfree v.1).1 v.2).2
    constructor
    · intro h
      have hc : Continuous fun v : M.free => (⟨v.1.2, hmem v⟩ : (𝓡∂ 1).boundary X.carrier) :=
        Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val :
          Continuous fun v : M.free => v.1.2) _
      exact congrArg Subtype.val ((hc.image_connectedComponent_eq_singleton w).subset
        ⟨w', ConnectedComponents.coe_eq_coe'.1 h.symm, rfl⟩).symm
    · intro h
      have hc : Continuous fun t : Icc (0 : ℝ) 1 => (⟨(t, w.1.2),
          (Set.ext_iff.1 hfree _).2 ⟨trivial, hmem w⟩⟩ : M.free) :=
        Continuous.subtype_mk (continuous_id.prodMk continuous_const :
          Continuous fun t : Icc (0 : ℝ) 1 => (t, w.1.2)) _
      have := congrArg hc.connectedComponentsMap
        (Subsingleton.elim (ConnectedComponents.mk w.1.1) (ConnectedComponents.mk w'.1.1))
      refine Eq.trans (congrArg ConnectedComponents.mk (Subtype.ext rfl)) (this.trans ?_)
      exact congrArg ConnectedComponents.mk (Subtype.ext (Prod.ext rfl h))
  have hin : ∀ a s, M.intervalEnd (.inl a) s = ((0 : Icc (0 : ℝ) 1), P.interval a s) := fun a s =>
    (intervalEnd_ofBordism_inl _ P P.reverse a s).trans (cylinder_inEnd (P.interval a s))
  have hout : ∀ a s, M.intervalEnd (.inr a) s =
      ((1 : Icc (0 : ℝ) 1), P.interval a (BordismB.intervalFlip s)) := fun a s =>
    (intervalEnd_ofBordism_inr _ P P.reverse a s).trans (cylinder_outEnd _)
  have hcin : ∀ c z, M.circleEnd (.inl c) z = ((0 : Icc (0 : ℝ) 1), P.circle c z) := fun c z =>
    (circleEnd_ofBordism_inl _ P P.reverse c z).trans (cylinder_inEnd _)
  have hcout : ∀ c z, M.circleEnd (.inr c) z = ((1 : Icc (0 : ℝ) 1), P.reverse.circle c z) :=
    fun c z => (circleEnd_ofBordism_inr _ P P.reverse c z).trans (cylinder_outEnd _)
  have hends : ∀ i (s : Icc (0 : ℝ) 1), s = 0 ∨ s = 1 → M.intervalEnd i s ∈ M.free := by
    rintro (a | a) s (rfl | rfl) <;>
      refine (Set.ext_iff.1 hfree _).2 ⟨trivial, ?_⟩ <;>
      simp only [hin, hout, hflip0, hflip1] <;> refine (P.mem_boundary_iff _).2 ⟨a, ?_⟩ <;> simp
  have hinj : ∀ {a b : α} {s t : Icc (0 : ℝ) 1}, P.interval a s = P.interval b t →
      a = b ∧ s = t := by
    intro a b s t h
    by_cases hab : a = b
    · subst hab
      exact ⟨rfl, P.injective_interval a h⟩
    · exact absurd h fun h => Set.disjoint_left.1 (P.disjoint_interval hab) ⟨s, rfl⟩ ⟨t, h.symm⟩
  let σ : Equiv.Perm (α ⊕ α) := Equiv.sumComm α α
  have hσ : ∀ i j, (M.intervalEnd i 1).2 = (M.intervalEnd j 0).2 ↔ j = σ i := by
    have h01 : (0 : Icc (0 : ℝ) 1) ≠ 1 := fun h => zero_ne_one (congrArg Subtype.val h)
    rintro (a | a) (b | b) <;> simp only [hin, hout, hflip0, hflip1, σ, Equiv.sumComm_apply,
      Sum.swap, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, iff_false]
    · exact fun h => h01 (hinj h).2.symm
    · exact ⟨fun h => (hinj h).1.symm, fun h => by rw [h]⟩
    · exact ⟨fun h => (hinj h).1.symm, fun h => by rw [h]⟩
    · exact fun h => h01 (hinj h).2
  let A : BoundaryArcs M.free (α ⊕ α) :=
    { start := fun i => ⟨M.intervalEnd i 0, hends i 0 (Or.inl rfl)⟩
      finish := fun i => ⟨M.intervalEnd i 1, hends i 1 (Or.inr rfl)⟩
      existsUnique_start := fun i =>
        ⟨σ i, (hmk _ _).2 ((hσ i _).2 rfl), fun j hj => (hσ i j).1 ((hmk _ _).1 hj)⟩
      existsUnique_finish := fun j => by
        refine ⟨σ.symm j, (hmk _ _).2 ((hσ _ j).2 (σ.apply_symm_apply j).symm), fun i hi => ?_⟩
        rw [(hσ i j).1 ((hmk _ _).1 hi), σ.symm_apply_apply] }
  have hwin : IsEmpty A.Window := by
    refine ⟨fun ⟨k, hk⟩ => ?_⟩
    obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe k
    obtain ⟨a, h | h⟩ := (P.mem_boundary_iff _).1 ((Set.ext_iff.1 hfree w.1).1 w.2).2
    · exact hk ⟨.inr a, (hmk _ _).2 (by simp [A, hout, hflip1, h])⟩
    · exact hk ⟨.inl a, (hmk _ _).2 (by simp [A, hin, h])⟩
  refine ⟨e, A, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, fun p => ⟨?_, ?_⟩⟩
  · refine Equiv.ext fun i => ?_
    rw [BoundaryArcs.succ_eq_iff, hmk]
    rcases i with a | a <;> exact (hσ _ _).2 rfl
  · rintro (c | c) z
    · refine hemk (.inl c) _ ?_
      exact (Set.ext_iff.1 (hπc c) _).2 ⟨z, (congrArg Prod.snd (hcin c z)).symm⟩
    · refine hemk (.inl c) _ ?_
      exact (Set.ext_iff.1 (hπc c) _).2 ⟨_, (congrArg Prod.snd (hcout c z)).symm⟩
  · rintro (a | a) s
    · refine hemk (.inr a) _ ?_
      exact (Set.ext_iff.1 (hπa a) _).2 ⟨s, (congrArg Prod.snd (hin a s)).symm⟩
    · refine hemk (.inr a) _ ?_
      exact (Set.ext_iff.1 (hπa a) _).2 ⟨_, (congrArg Prod.snd (hout a s)).symm⟩
  · rw [Nat.card_of_isEmpty]
    rfl
  · have : CompactSpace (Manifold.OverHalfSpace 1 Circle) :=
      (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).toHomeomorph.compactSpace
    have hprod : ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {f : Z → X.carrier},
        Continuous f → Injective f → ∀ i, ConnectedComponents.mk ⁻¹' {π i} = range f →
        AlgebraicTopology.eulerCharacteristic (M.component (e i)) =
          AlgebraicTopology.eulerCharacteristic Z := by
      intro Z _ _ f hf hi i hr
      rw [← eulerCharacteristic_icc_prod Z]
      have hemb : Topology.IsEmbedding (fun q : Icc (0 : ℝ) 1 × Z => (q.1, f q.2)) :=
        ((continuous_fst.prodMk (hf.comp continuous_snd)).isClosedEmbedding
          fun q q' h => Prod.ext (congrArg Prod.fst h :) (hi (congrArg Prod.snd h :))).isEmbedding
      refine (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
        (hemb.toHomeomorph.trans (Homeomorph.setCongr ?_))).symm
      rw [hec, hr]
      ext ⟨t, x⟩
      exact ⟨fun ⟨q, hq⟩ => ⟨q.2, congrArg Prod.snd hq⟩, fun ⟨z, hz⟩ => ⟨(t, z), Prod.ext rfl hz⟩⟩
    rcases p with c | a
    · refine (hprod (P.isLocalDiffeomorph_circle c).contMDiff.continuous (P.injective_circle c) _
        (hπc c)).trans ?_
      rw [← AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
          (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).toHomeomorph,
        show AlgebraicTopology.eulerCharacteristic Circle = 0 from
        BordismB.eulerCharacteristic_circle]
      have h1 : Sum.elim Sum.inl (Sum.inl ∘ (Equiv.refl γ).symm) ⁻¹' {(Sum.inl c : γ ⊕ α)} =
          {(Sum.inl c : γ ⊕ γ), Sum.inr c} := by
        ext (x | x) <;> simp
      have h2 : Sum.elim Sum.inr (Sum.inr ∘ (Equiv.refl α).symm) ⁻¹' {(Sum.inl c : γ ⊕ α)} =
          (∅ : Set (α ⊕ α)) := by
        ext (x | x) <;> simp
      show (0 : ℤ) = 2 - 2 * ((0 : ℕ) : ℤ) -
        ((Sum.elim Sum.inl (Sum.inl ∘ (Equiv.refl γ).symm) ⁻¹' {(Sum.inl c : γ ⊕ α)}).ncard + 0 +
          SurfaceDatum.cycleCount
            (SurfaceDatum.cylinderDatum (Equiv.refl γ) (Equiv.refl α)).succ
            (Sum.elim Sum.inr (Sum.inr ∘ (Equiv.refl α).symm) ⁻¹' {(Sum.inl c : γ ⊕ α)}) : ℕ)
      rw [h1, h2, ncard_pair (by simp), SurfaceDatum.cycleCount, image_empty, ncard_empty]
      norm_num
    · refine (hprod (P.isLocalDiffeomorph_interval a).contMDiff.continuous (P.injective_interval a)
        _
        (hπa a)).trans ?_
      rw [show AlgebraicTopology.eulerCharacteristic (Icc (0 : ℝ) 1) = 1 from
          BordismB.eulerCharacteristic_interval]
      have h1 : Sum.elim Sum.inl (Sum.inl ∘ (Equiv.refl γ).symm) ⁻¹' {(Sum.inr a : γ ⊕ α)} =
          (∅ : Set (γ ⊕ γ)) := by
        ext (x | x) <;> simp
      have h2 : Sum.elim Sum.inr (Sum.inr ∘ (Equiv.refl α).symm) ⁻¹' {(Sum.inr a : γ ⊕ α)} =
          {(Sum.inl a : α ⊕ α), Sum.inr a} := by
        ext (x | x) <;> simp
      set σ' := (SurfaceDatum.cylinderDatum (Equiv.refl γ) (Equiv.refl α)).succ with hσ'
      have h3 : (Quotient.mk (SameCycle.setoid σ') (Sum.inl a)) =
          Quotient.mk (SameCycle.setoid σ') (Sum.inr a) :=
        Quotient.sound ⟨1, by simp [hσ', SurfaceDatum.cylinderDatum]⟩
      show (1 : ℤ) = 2 - 2 * ((0 : ℕ) : ℤ) -
        ((Sum.elim Sum.inl (Sum.inl ∘ (Equiv.refl γ).symm) ⁻¹' {(Sum.inr a : γ ⊕ α)}).ncard + 0 +
          SurfaceDatum.cycleCount σ'
            (Sum.elim Sum.inr (Sum.inr ∘ (Equiv.refl α).symm) ⁻¹' {(Sum.inr a : γ ⊕ α)}) : ℕ)
      rw [h1, h2, ncard_empty, SurfaceDatum.cycleCount, image_pair, h3, pair_eq_singleton,
        ncard_singleton]
      norm_num

end MarkedSurface

end OpenClosedTFT
