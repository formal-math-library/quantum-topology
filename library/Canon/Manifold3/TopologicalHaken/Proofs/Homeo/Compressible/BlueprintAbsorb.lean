/-
Removing the balls at the leaves of stars.
-/
import Canon.Lemmas.LowDimensionalTopology.EdgeSlides
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BlueprintRestrict

/-!
# Removing balls at the leaves

If the pairs of a blueprint are stars at hubs, with loops there, and some labels outside the hubs
bound balls, then a manifold built from it is built from the rest of the core.

## Main definitions

* `LowDimensionalTopology.Blueprint.IsBallPart`, `LowDimensionalTopology.Blueprint.IsPart`.

## Main results

* `LowDimensionalTopology.Blueprint.exists_isPart`: leaves that bound balls are removed.
-/

open AlgebraicTopology Set Topology Function Metric
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology.Blueprint

variable {X K K' V W ι : Type} [TopologicalSpace X] [TopologicalSpace K] [TopologicalSpace K']

/-- A part of the core is a ball with one label. -/
structure IsBallPart (P : Blueprint K V ι) (b : V) (B : Set K) : Prop where
  /-- It is open and closed. -/
  isClopen : IsClopen B
  /-- It is a ball. -/
  nonempty_homeomorph : Nonempty (B ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
  /-- Its boundary is the label. -/
  vert_eq : B ∩ manifoldBoundary 3 K = P.vert b

/-- A blueprint is what another is outside some labels and the parts `B` of these. -/
structure IsPart (P : Blueprint K V ι) (Q : Blueprint K' W ι) (j : C(K', K)) (w : W → V)
    (B : V → Set K) (S : Set V) : Prop where
  /-- The smaller core is open in the core. -/
  isOpenEmbedding : IsOpenEmbedding j
  /-- It misses just the parts. -/
  range_eq : range j = (⋃ b ∈ S, B b)ᶜ
  /-- The labels are distinct. -/
  injective : Injective w
  /-- They are the other labels. -/
  range_label : range w = Sᶜ
  /-- The labels name the same components. -/
  vert_eq : ∀ v, Q.vert v = j ⁻¹' P.vert (w v)
  /-- They have the same colours. -/
  colour_eq : ∀ v, Q.colour v = P.colour (w v)
  /-- The orientation is the same. -/
  sign : ∀ f : C(manifoldInterior 3 K', manifoldInterior 3 K),
    (∀ x, (f x : K) = j x) → HasOrientationSign f Q.orient P.orient 1

variable {P : Blueprint K V ι} {hX : IsTopologicalManifoldWithBoundary 3 X}
  {O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop} {col : ι → Set X}

/-- An absorption: one leaf that bounds a ball is removed. -/
abbrev Absorbs (hX : IsTopologicalManifoldWithBoundary 3 X)
    (O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop)
    (col : ι → Set X) : Prop :=
  ∀ (K V : Type) [TopologicalSpace K] [Finite V] (P : Blueprint K V ι) (h b : V) (B : Set K)
    (hB : IsClopen B) (G : Multiset ({v // v ≠ b} × {v // v ≠ b})), P.IsProper →
    P.IsBuilt hX O col → h ≠ b → P.IsBallPart b B →
    P.edges = (h, b) ::ₘ G.map (Prod.map Subtype.val Subtype.val) →
      (P.restrict hB.compl.isOpen (· ≠ b) G).IsProper ∧
        (P.restrict hB.compl.isOpen (· ≠ b) G).IsBuilt hX O col

/-- **Leaves that bound balls are removed.** -/
theorem exists_isPart (hA : Absorbs hX O col) [Fintype V] [DecidableEq V] (hP : P.IsProper)
    (hb : P.IsBuilt hX O col) (hub : ι → V) (L : Multiset V) (hL : ∀ v ∈ L, v = hub (P.colour v))
    (hedges : P.edges = EdgeSlides.stars P.colour hub + L.map fun v => (v, v))
    (B : V → Set K) (S : Finset V) (hS : ∀ b ∈ S, b ≠ hub (P.colour b) ∧ P.IsBallPart b (B b))
    (hhub : ∀ v, hub (P.colour v) ∉ S)
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (B a) (B b)) :
    ∃ (K' W : Type) (_ : TopologicalSpace K') (_ : Finite W) (Q : Blueprint K' W ι)
      (j : C(K', K)) (w : W → V), Q.IsProper ∧ Q.IsBuilt hX O col ∧
      IsPart P Q j w B S ∧ Q.edges.map (Prod.map w w) =
        P.edges.filter fun e => e.2 ∉ S := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨K, V, inferInstance, inferInstance, P, ContinuousMap.id K, id, hP, hb,
      ⟨IsOpenEmbedding.id, by simp, injective_id, by simp, fun v => rfl, fun v => rfl,
        fun f hf => ?_⟩, by simp⟩
    rw [show f = ContinuousMap.id _ from ContinuousMap.ext fun x => Subtype.ext (hf x)]
    exact hasOrientationSign_id _
  | @insert b S hbS ih =>
    obtain ⟨hbhub, hball⟩ := hS b (Finset.mem_insert_self b S)
    obtain ⟨K', W, _, _, Q, j, w, hQ, hQb, hpart, hQe⟩ := ih
      (fun a ha => hS a (Finset.mem_insert_of_mem ha))
      (fun v hv => hhub v (Finset.mem_insert_of_mem hv))
      (fun a ha a' ha' => hdisj a (Finset.mem_insert_of_mem ha) a' (Finset.mem_insert_of_mem ha'))
    classical
    have hget : ∀ v ∉ S, ∃ u, w u = v := fun v hv =>
      hpart.range_label.ge (show v ∈ (S : Set V)ᶜ from hv)
    obtain ⟨b', hb'⟩ := hget b hbS
    obtain ⟨h', hh'⟩ := hget (hub (P.colour b)) fun hm =>
      hhub b (Finset.mem_insert_of_mem hm)
    have hsub : B b ⊆ range j := by
      rw [hpart.range_eq, subset_compl_iff_disjoint_right]
      simp only [disjoint_iUnion_right, Finset.mem_coe]
      exact fun a ha => hdisj b (Finset.mem_insert_self b S) a (Finset.mem_insert_of_mem ha)
        fun e => hbS (e ▸ ha)
    have hBc : IsClopen (j ⁻¹' B b) := hball.isClopen.preimage j.continuous
    have hbd : ∀ x, x ∈ manifoldBoundary 3 K' ↔ j x ∈ manifoldBoundary 3 K := fun x => by
      haveI : Nonempty K' := ⟨x⟩
      exact Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff
        (hpart.isOpenEmbedding.toOpenPartialHomeomorph j) (mem_univ x)
    have hball' : Q.IsBallPart b' (j ⁻¹' B b) := by
      refine ⟨hBc, hball.nonempty_homeomorph.map fun e => Homeomorph.trans ?_ e, ?_⟩
      · refine Topology.IsEmbedding.toHomeomorphOfSurjective (f := fun x => ⟨j x.1, x.2⟩)
          ((hpart.isOpenEmbedding.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict (B b)
            fun x => x.2) fun y => ?_
        obtain ⟨x, hx⟩ := hsub y.2
        exact ⟨⟨x, show j x ∈ B b from hx ▸ y.2⟩, Subtype.ext hx⟩
      · rw [hpart.vert_eq, hb', ← hball.vert_eq]
        ext x
        simp [hbd]
    -- the leaf is in one pair
    have hstar : ∀ e ∈ P.edges, e.2 = b → e = (hub (P.colour b), b) := by
      intro e he e2
      rw [hedges, Multiset.mem_add] at he
      rcases he with he | he
      · obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 he
        obtain rfl : v = b := e2
        rfl
      · obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 he
        obtain rfl : v = b := e2
        exact absurd (hL v hv) hbhub
    have hfst : ∀ e ∈ P.edges, e.1 ≠ b := by
      intro e he e1
      rw [hedges, Multiset.mem_add] at he
      rcases he with he | he
      · obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 he
        exact hhub v (e1 ▸ Finset.mem_insert_self b S)
      · obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 he
        obtain rfl : v = b := e1
        exact hbhub (hL v hv)
    have hcount : P.edges.count (hub (P.colour b), b) = 1 := by
      have hinj : Injective fun v : V => (hub (P.colour v), v) := fun _ _ e => (Prod.mk.inj e).2
      rw [hedges, Multiset.count_add, EdgeSlides.stars,
        Multiset.count_map_eq_count' _ _ hinj, Multiset.count_eq_one_of_mem (Finset.nodup _)
          (Finset.mem_filter.2 ⟨Finset.mem_univ b, hbhub⟩), Nat.add_eq_left,
        Multiset.count_eq_zero]
      intro hm
      obtain ⟨v, hv, e⟩ := Multiset.mem_map.1 hm
      obtain ⟨e1, rfl⟩ := Prod.mk.inj e
      exact hbhub e1
    have hwinj : Injective (Prod.map w w) := hpart.injective.prodMap hpart.injective
    have hQmem : (h', b') ∈ Q.edges := by
      rw [← Multiset.mem_map_of_injective hwinj, hQe, Multiset.mem_filter]
      exact ⟨by
        rw [Prod.map_apply, hh', hb', ← Multiset.count_pos, hcount]
        exact one_pos, by simpa [hb'] using hbS⟩
    obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hQmem
    have hRb : ∀ e ∈ R, e.1 ≠ b' ∧ e.2 ≠ b' := by
      intro e he
      have hm : Prod.map w w e ∈ P.edges := by
        have h1 : Prod.map w w e ∈ Q.edges.map (Prod.map w w) :=
          Multiset.mem_map_of_mem _ (hR ▸ Multiset.mem_cons_of_mem he)
        rw [hQe] at h1
        exact (Multiset.mem_filter.1 h1).1
      refine ⟨fun e1 => hfst _ hm (by simp [Prod.map, e1, hb']), fun e2 => ?_⟩
      have h2 := hstar _ hm (by simp [Prod.map, e2, hb'])
      have h3 : e = (h', b') := hwinj (h2.trans (by simp [Prod.map, hh', hb']))
      have h4 : 2 ≤ (Q.edges.map (Prod.map w w)).count (Prod.map w w (h', b')) := by
        rw [Multiset.count_map_eq_count' _ _ hwinj, hR, Multiset.count_cons_self]
        have := Multiset.count_pos.2 (h3 ▸ he)
        omega
      rw [hQe, Prod.map_apply, hh', hb', Multiset.count_filter] at h4
      split_ifs at h4 <;> omega
    let G : Multiset ({v // v ≠ b'} × {v // v ≠ b'}) :=
      R.pmap (fun e he => (⟨e.1, he.1⟩, ⟨e.2, he.2⟩)) hRb
    have hG : G.map (Prod.map Subtype.val Subtype.val) = R := by
      simp only [G, Multiset.map_pmap]
      exact (Multiset.pmap_eq_map _ id R hRb).trans (Multiset.map_id R)
    have hne : h' ≠ b' := fun e => hbhub ((hb'.symm.trans (congrArg w e.symm)).trans hh')
    obtain ⟨hQ', hQb'⟩ := hA K' W Q h' b' (j ⁻¹' B b) hBc G hQ hQb hne hball' (by rw [hG, hR])
    let i : C(↥(j ⁻¹' B b)ᶜ, K') := ⟨Subtype.val, continuous_subtype_val⟩
    refine ⟨_, _, inferInstance, inferInstance, _, j.comp i,
      fun v : {v // v ≠ b'} => w v.1, hQ', hQb',
      ⟨?_, ?_, ?_, ?_, fun v => ?_, fun v => hpart.colour_eq v.1, ?_⟩,
      ?_⟩
    · exact hpart.isOpenEmbedding.comp hBc.compl.isOpen.isOpenEmbedding_subtypeVal
    · ext x
      simp only [Finset.mem_coe, Finset.mem_insert, mem_compl_iff, mem_iUnion, mem_range,
        ContinuousMap.comp_apply]
      constructor
      · rintro ⟨⟨y, hy⟩, rfl⟩ ⟨a, (rfl | ha), hx⟩
        · exact hy hx
        · exact (hpart.range_eq.le ⟨y, rfl⟩) (mem_iUnion₂.2 ⟨a, ha, hx⟩)
      · intro hx
        obtain ⟨y, rfl⟩ : x ∈ range j := hpart.range_eq.ge fun hm => by
          obtain ⟨a, ha, h⟩ := mem_iUnion₂.1 hm
          exact hx ⟨a, Or.inr ha, h⟩
        exact ⟨⟨y, fun h => hx ⟨b, Or.inl rfl, h⟩⟩, rfl⟩
    · exact fun u v e => Subtype.ext (hpart.injective e)
    · ext v
      simp only [Finset.coe_insert, mem_compl_iff, mem_insert_iff, not_or, mem_range,
        Finset.mem_coe]
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨fun e => u.2 (hpart.injective (e.trans hb'.symm)), hpart.range_label.le ⟨u.1, rfl⟩⟩
      · rintro ⟨hv, hvS⟩
        obtain ⟨u, rfl⟩ := hget v hvS
        exact ⟨⟨u, fun e => hv (e ▸ hb')⟩, rfl⟩
    · exact congrArg (Subtype.val ⁻¹' ·) (hpart.vert_eq _)
    · intro f hf
      let g : C(manifoldInterior 3 K', manifoldInterior 3 K) :=
        ⟨fun x => ⟨j x, not_not.1 fun h => (hbd x).2 h x.2⟩,
          (j.continuous.comp continuous_subtype_val).subtype_mk _⟩
      have h1 : HasOrientationSign (subInteriorMap hBc.compl.isOpen)
          (pullbackOrientation (subInteriorMap hBc.compl.isOpen) Q.orient) Q.orient 1 :=
        fun z x hz => by
          show Q.orient ((1 : ℤˣ) • _) _
          rw [one_smul]
          exact mapsOrientation_pullbackOrientation_self hQ.isOrientation
            (isOpenEmbedding_subInteriorMap _).injective z x hz
      rw [show f = g.comp (subInteriorMap hBc.compl.isOpen) from
        ContinuousMap.ext fun x => Subtype.ext (hf x)]
      exact one_mul (1 : ℤˣ) ▸ h1.comp (hpart.sign g fun x => rfl)
    · show G.map (Prod.map (fun v => w v.1) fun v => w v.1) = _
      calc G.map (Prod.map (fun v => w v.1) fun v => w v.1)
          = (G.map (Prod.map Subtype.val Subtype.val)).map (Prod.map w w) := by
            rw [Multiset.map_map]; rfl
        _ = R.map (Prod.map w w) := by rw [hG]
        _ = (Q.edges.map (Prod.map w w)).filter fun e => e.2 ≠ b := by
            rw [hR, Multiset.map_cons, Multiset.filter_cons_of_neg _ (by simp [Prod.map, hb']),
              Multiset.filter_eq_self.2]
            intro e he
            obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 he
            exact fun e2 => (hRb u hu).2 (hpart.injective (e2.trans hb'.symm))
        _ = P.edges.filter fun e => e.2 ∉ insert b S := by
            rw [hQe, Multiset.filter_filter]
            exact Multiset.filter_congr fun e _ => by simp [not_or]

end LowDimensionalTopology.Blueprint
