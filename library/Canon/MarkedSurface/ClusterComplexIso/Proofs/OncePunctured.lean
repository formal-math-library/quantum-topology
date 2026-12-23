/-
The cluster complex of a once-punctured closed surface is its arc complex.
-/
import Canon.MarkedSurface.ClusterComplexIso.Proofs.OncePuncturedAssembly
import Canon.MarkedSurface.ClusterComplexIso.Statements
import Canon.MarkedSurface.TaggedArc.Proofs.IdealTriangulationExists
import Canon.MarkedSurface.TaggedArc.Proofs.OncePunctured

/-!
# Closed surfaces with one puncture: the cluster complex

The proof of `MarkedSurface.clusterComplex_iso_arcComplex_of_oncePunctured`.
-/

open scoped Manifold ContDiff

namespace MarkedSurface

open ClusterAlgebra Cluster

universe u v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- With a single marked point both ends of every arc are at it. -/
theorem ends_eq_singleton {x : S} (a : Arc (𝓡∂ 2) ({x} : Finset S)) : a.ends = {x} := by
  induction a using Quot.ind with
  | mk C =>
    obtain ⟨⟨γ, -, hr, h0, -⟩, -⟩ := C.2
    refine Set.Subset.antisymm (fun y hy => by simpa using hy.2) ?_
    rintro y rfl
    exact ⟨hr ▸ ⟨0, by simpa using h0⟩, by simp⟩

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- With a single marked point compatible tagged arcs have the same tags. -/
theorem notched_eq_of_compatible {x : S}
    (hends : ∀ a : Arc (𝓡∂ 2) ({x} : Finset S), a.ends = {x})
    {α β : TaggedArc (𝓡∂ 2) ({x} : Finset S)} (h : α.Compatible β) : α.notched = β.notched := by
  have key : x ∈ α.notched ↔ x ∈ β.notched := by
    by_cases he : α.arc = β.arc
    · obtain ⟨z, hz, hz'⟩ := h.2.2 he
      obtain rfl : z = x := by simpa [hends] using hz
      exact hz'
    · exact h.2.1 he x (by simp [hends]) (by simp [hends])
  ext y
  constructor <;> intro hy
  · obtain rfl : y = x := by simpa [hends] using (α.notched_subset hy).1
    exact key.1 hy
  · obtain rfl : y = x := by simpa [hends] using (β.notched_subset hy).1
    exact key.2 hy

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- With a single marked point `x` every arc may be tagged plain, and notched if `x` is a
puncture; a tagged triangulation whose tags are all the same is an ideal triangulation. -/
theorem exists_tag_embedding {x : S} {σ : Set S}
    (hσ : σ ⊆ {y | y = x ∧ IsPuncture (𝓡∂ 2) ({x} : Finset S) y})
    (hne : ∀ T : Set (Arc (𝓡∂ 2) ({x} : Finset S)), IsIdealTriangulation T → T.Nonempty) :
    ∃ (e : Arc (𝓡∂ 2) ({x} : Finset S) ↪ TaggedArc (𝓡∂ 2) ({x} : Finset S))
      (η : flipGraph (𝓡∂ 2) ({x} : Finset S) ↪g taggedFlipGraph (𝓡∂ 2) ({x} : Finset S)),
      (∀ a, (e a).arc = a ∧ (e a).notched = σ) ∧
      (∀ s, s ∈ arcComplex (𝓡∂ 2) ({x} : Finset S) ↔
        s.map e ∈ taggedArcComplex (𝓡∂ 2) ({x} : Finset S)) ∧
      (∀ T, (η T).1 = e '' T.1) ∧
      ∀ U, (∀ α ∈ U.1, α.notched = σ) → U ∈ Set.range η := by
  classical
  have hends := ends_eq_singleton (x := x)
  have hmono : ∀ a : Arc (𝓡∂ 2) ({x} : Finset S), ¬ a.CutsOutOncePuncturedMonogon := by
    rintro a ⟨C, hC, e, -, -, h1⟩
    have hx : x ∈ C ∩ ↑({x} : Finset S) := by
      have h : x ∈ a.ends := by simp [hends a]
      obtain ⟨hC, rfl⟩ := hC
      exact h
    rw [Set.ncard_eq_one] at h1
    obtain ⟨y, hy⟩ := h1
    have hy' : y ∈ (Set.range e ∩ ↑({x} : Finset S)) \ C := hy ▸ rfl
    obtain rfl : y = x := by simpa using hy'.1.2
    exact hy'.2 hx.1
  let e : Arc (𝓡∂ 2) ({x} : Finset S) ↪ TaggedArc (𝓡∂ 2) ({x} : Finset S) :=
    ⟨fun a => ⟨a, σ, fun y hy => ⟨by simpa [hends] using (hσ hy).1, (hσ hy).2⟩, hmono a⟩,
      fun a b h => congrArg TaggedArc.arc h⟩
  have he : ∀ a, (e a).notched = σ := fun _ => rfl
  have hcompat : ∀ a b, (e a).Compatible (e b) ↔ a.Compatible b := fun a b =>
    ⟨fun h => h.1, fun h => ⟨h, fun _ y _ _ => Iff.rfl, fun _ =>
      ⟨x, by simp [e, hends], Iff.rfl⟩⟩⟩
  have hplain : ∀ α : TaggedArc (𝓡∂ 2) ({x} : Finset S), α.notched = σ → e α.arc = α :=
    fun α h => TaggedArc.ext rfl h.symm
  have htri : ∀ T, IsIdealTriangulation T → IsTaggedTriangulation (e '' T) := by
    intro T hT
    refine ⟨?_, fun β hβ => ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact (hcompat a b).2 (hT.1 ha hb fun h => hab (congrArg e h))
    · obtain ⟨a₀, ha₀⟩ := hne T hT
      have hplainβ : β.notched = σ := by
        rw [← he a₀]
        exact notched_eq_of_compatible hends (hβ (e a₀) ⟨a₀, ha₀, rfl⟩)
      refine ⟨β.arc, hT.2 β.arc fun a ha => ?_, hplain β hplainβ⟩
      exact (hcompat β.arc a).1 ((hplain β hplainβ).symm ▸ hβ (e a) ⟨a, ha, rfl⟩)
  let η : flipGraph (𝓡∂ 2) ({x} : Finset S) ↪g taggedFlipGraph (𝓡∂ 2) ({x} : Finset S) :=
    { toFun := fun T => ⟨e '' T.1, htri T.1 T.2⟩
      inj' := fun T T' h => Subtype.ext
        (Set.image_injective.2 e.injective (congrArg Subtype.val h))
      map_rel_iff' := fun {T T'} => by
        change ((e '' T.1 \ e '' T'.1).ncard = 1 ∧ (e '' T'.1 \ e '' T.1).ncard = 1) ↔
          ((T.1 \ T'.1).ncard = 1 ∧ (T'.1 \ T.1).ncard = 1)
        rw [← Set.image_sdiff e.injective, ← Set.image_sdiff e.injective,
          Set.ncard_image_of_injective _ e.injective, Set.ncard_image_of_injective _ e.injective] }
  refine ⟨e, η, fun a => ⟨rfl, rfl⟩, fun s => ?_, fun T => rfl, fun U hU => ?_⟩
  · refine and_congr (Finset.map_nonempty).symm ?_
    rw [Finset.coe_map]
    refine ⟨fun h => ?_, fun h a ha b hb hab => ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact (hcompat a b).2 (h ha hb fun h' => hab (congrArg e h'))
    · exact (hcompat a b).1 (h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ fun h' => hab (e.injective h'))
  · have hUe : e '' (TaggedArc.arc '' U.1) = U.1 := by
      rw [Set.image_image]
      exact (Set.image_congr fun α hα => hplain α (hU α hα)).trans (Set.image_id' _)
    refine ⟨⟨TaggedArc.arc '' U.1, ?_, fun b hb => ?_⟩, Subtype.ext hUe⟩
    · rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hab
      exact (U.2.1 hα hβ fun h => hab (congrArg TaggedArc.arc h)).1
    · refine ⟨e b, U.2.2 (e b) fun α hα => ?_, rfl⟩
      rw [← hplain α (hU α hα)]
      exact (hcompat b α.arc).2 (hb _ ⟨α, hα, rfl⟩)

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- The marked point of a closed surface is a puncture. -/
theorem isPuncture_of_isOfType {g : ℕ} (hS : Surface.IsOfType S g 0 0) {x : S} :
    IsPuncture (𝓡∂ 2) ({x} : Finset S) x :=
  have := hS.boundarylessManifold (𝓡∂ 2)
  ⟨Finset.mem_singleton_self x, BoundarylessManifold.isInteriorPoint⟩

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- Exchanges of arcs join any two ideal triangulations, and compatibility any two arcs. -/
theorem connected_of_hasExchanges {x : S} {ι : Type*} [DecidableEq ι]
    (hr : Cluster.FlipSystem.HasExchanges (Arc.Compatible (I := 𝓡∂ 2) (M := ({x} : Finset S))) ι)
    (hne : ∃ T : Set (Arc (𝓡∂ 2) ({x} : Finset S)), IsIdealTriangulation T)
    (h2 : ∀ T : Set (Arc (𝓡∂ 2) ({x} : Finset S)), IsIdealTriangulation T → 1 < T.ncard) :
    (flipGraph (𝓡∂ 2) ({x} : Finset S)).Connected ∧
      ∀ a b : Arc (𝓡∂ 2) ({x} : Finset S), Relation.ReflTransGen Arc.Compatible a b := by
  obtain ⟨T₀, hT₀⟩ := hne
  have step : ∀ X Y, Cluster.FlipSystem.IsExchange
      (Arc.Compatible (I := 𝓡∂ 2) (M := ({x} : Finset S))) X Y →
      ∃ (hX : IsIdealTriangulation X) (hY : IsIdealTriangulation Y),
        (flipGraph (𝓡∂ 2) ({x} : Finset S)).Adj ⟨X, hX⟩ ⟨Y, hY⟩ ∧ (X ∩ Y).Nonempty := by
    rintro X Y ⟨hX, hY, u, hu, y, hy, rfl⟩
    have hyu : y ≠ u := fun e => hy (e ▸ hu)
    refine ⟨hX, hY, ⟨?_, ?_⟩, ?_⟩
    · rw [show X \ insert y (X \ {u}) = {u} by
        ext z
        refine ⟨fun h => by_contra fun hz => h.2 (Or.inr ⟨h.1, hz⟩), ?_⟩
        rintro rfl
        exact ⟨hu, fun h => h.elim (fun e => hyu e.symm) fun h => h.2 rfl⟩, Set.ncard_singleton]
    · rw [show insert y (X \ {u}) \ X = {y} by
        ext z
        refine ⟨fun h => h.1.resolve_right fun h' => h.2 h'.1, ?_⟩
        rintro rfl
        exact ⟨Or.inl rfl, hy⟩, Set.ncard_singleton]
    · obtain ⟨v, hv, hvu⟩ := Set.exists_ne_of_one_lt_ncard (h2 X hX) u
      exact ⟨v, hv, Or.inr ⟨hv, hvu⟩⟩
  refine ⟨(SimpleGraph.connected_iff _).2 ⟨fun U V => ?_, ⟨⟨T₀, hT₀⟩⟩⟩, fun a b => ?_⟩
  · obtain ⟨U, hU⟩ := U
    obtain ⟨V, hV⟩ := V
    suffices ∀ W, Relation.ReflTransGen (Cluster.FlipSystem.IsExchange Arc.Compatible) U W →
        ∀ hW, (flipGraph (𝓡∂ 2) ({x} : Finset S)).Reachable ⟨U, hU⟩ ⟨W, hW⟩ from
      this V (hr.connected hU hV) hV
    intro W h
    induction h with
    | refl => exact fun _ => .refl _
    | tail _ hs ih =>
      intro hW
      obtain ⟨hX, hY, hadj, hne⟩ := step _ _ hs
      exact (ih hX).trans (SimpleGraph.Adj.reachable hadj)
  · classical
    obtain ⟨X, hX, ha⟩ := hr.exists_superset {a} (by simp)
    obtain ⟨Y, hY, hb⟩ := hr.exists_superset {b} (by simp)
    have within : ∀ {Z}, IsIdealTriangulation Z → ∀ {u v}, u ∈ Z → v ∈ Z →
        Arc.Compatible (I := 𝓡∂ 2) (M := ({x} : Finset S)) u v := fun {Z} hZ {u v} hu hv => by
      by_cases e : u = v
      · exact Or.inl e
      · exact hZ.1 hu hv e
    suffices ∀ Z, Relation.ReflTransGen (Cluster.FlipSystem.IsExchange Arc.Compatible) X Z →
        IsIdealTriangulation Z → ∀ c ∈ Z, Relation.ReflTransGen Arc.Compatible a c from
      this Y (hr.connected hX hY) hY b (hb (by simp))
    intro Z h
    induction h with
    | refl => exact fun hZ c hc => .single (within hZ (ha (by simp)) hc)
    | tail _ hs ih =>
      intro hZ c hc
      obtain ⟨hW, -, -, v, hv, hv'⟩ := step _ _ hs
      exact (ih hW v hv).tail (within hZ hv' hc)

/-- **The cluster complex of a once-punctured closed surface is its arc complex.**

Route: the source covers the exchange graph by the graph of flips with a proposition of Fomin and
Zelevinsky (its 9.21), for which squares and pentagons must generate the cycles of flips (3.10), and
tells the variables apart by their denominators (the Laurent phenomenon, 8.6). Departure: none of
these is used. The seeds come from lengths in the universal cover, which do not depend on a path of
flips and differ for different arcs (`Cluster.Farey.exists_seedRule`). Arcs are orbits of pairs of
cusps (`MarkedSurface.arcOrbit_bijective`); each arc of a triangulation flips, no triangle being
self-folded, and flips connect all triangulations, by combing in place of the theorem of Hatcher
that the source cites (`MarkedSurface.hasExchanges_arc_of_oncePunctured`); a flip mutates the signed
adjacency matrix, Proposition 4.8 of the source (`FareySet.IdealTriangulation.isArcMatrix_flip`).
From this `Cluster.FlipSystem.SeedRule.exists_iso` makes the two isomorphisms. -/
theorem clusterComplex_iso_arcComplex_of_oncePunctured_proved
    (o : Manifold.Orientation (𝓡∂ 2) S)
    {g : ℕ} (hg : 1 ≤ g) (hS : Surface.IsOfType S g 0 0) (p : S) :
    (∀ T : Set (Arc (𝓡∂ 2) ({p} : Finset S)), IsIdealTriangulation T → T.ncard = 6 * g - 3) ∧
    (∀ {n : ℕ} (T : Fin n → Arc (𝓡∂ 2) ({p} : Finset S)) (R : Realisation o T) (i : Fin n),
      ¬ R.IsFolded i) ∧
    (∃ T : Fin (6 * g - 3) → Arc (𝓡∂ 2) ({p} : Finset S), Function.Injective T ∧
      IsIdealTriangulation (Set.range T) ∧ ∃ B, IsSignedAdjacencyMatrix o T B) ∧
    (∀ σ : Set S, σ = ∅ ∨ σ = {p} →
      ∃ (e : Arc (𝓡∂ 2) ({p} : Finset S) ↪ TaggedArc (𝓡∂ 2) ({p} : Finset S))
        (η : flipGraph (𝓡∂ 2) ({p} : Finset S) ↪g taggedFlipGraph (𝓡∂ 2) ({p} : Finset S)),
        (∀ a, (e a).arc = a ∧ (e a).notched = σ) ∧
        (∀ s, s ∈ arcComplex (𝓡∂ 2) ({p} : Finset S) ↔
          s.map e ∈ taggedArcComplex (𝓡∂ 2) ({p} : Finset S)) ∧
        (∀ T, (η T).1 = e '' T.1) ∧
        ∀ U, (∀ α ∈ U.1, α.notched = σ) → U ∈ Set.range η) ∧
    ((∀ α : TaggedArc (𝓡∂ 2) ({p} : Finset S), α.notched = ∅ ∨ α.notched = {p}) ∧
      (∀ α β : TaggedArc (𝓡∂ 2) ({p} : Finset S), α.Compatible β → α.notched = β.notched) ∧
      (∀ U U', (taggedFlipGraph (𝓡∂ 2) ({p} : Finset S)).Adj U U' →
        ∀ α ∈ U.1, ∀ β ∈ U'.1, α.notched = β.notched) ∧
      (flipGraph (𝓡∂ 2) ({p} : Finset S)).Connected ∧
      ∀ a b : Arc (𝓡∂ 2) ({p} : Finset S), Relation.ReflTransGen Arc.Compatible a b) ∧
    ∀ {n : ℕ} (T : Fin n → Arc (𝓡∂ 2) ({p} : Finset S)), Function.Injective T →
      IsIdealTriangulation (Set.range T) →
      (∃! B, IsSignedAdjacencyMatrix o T B) ∧
      ∀ {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
        [Algebra (MonoidAlgebra ℤ P) F] (S₀ A₁ : SemifieldSeed P F (Fin n)),
        S₀.Reachable A₁ → IsSignedAdjacencyMatrix o T A₁.B →
        ∃ (φ : {z : F // z ∈ S₀.clusterVariables} ≃ Arc (𝓡∂ 2) ({p} : Finset S))
          (ψ : S₀.exchangeGraph ≃g flipGraph (𝓡∂ 2) ({p} : Finset S)),
          (∀ s, s ∈ S₀.clusterComplex ↔
            s.map φ.toEmbedding ∈ arcComplex (𝓡∂ 2) ({p} : Finset S)) ∧
          ∀ C, (ψ C).1 = φ '' SemifieldSeed.SeedClass.cluster C := by
  have hp : ∀ T : Set (Arc (𝓡∂ 2) ({p} : Finset S)), IsIdealTriangulation T → T.Nonempty :=
    fun T hT => Set.nonempty_of_ncard_ne_zero
      (by rw [ncard_idealTriangulation_of_isOfType o hg hS p hT]; omega)
  refine ⟨fun X hX => ncard_idealTriangulation_of_isOfType o hg hS p hX,
    fun T R i => R.not_isFolded_of_oncePunctured hS i, ?_,
    fun σ hσ => exists_tag_embedding (fun y hy => ?_) hp, ?_, fun {n} A hinj hA => ?_⟩
  · obtain ⟨n, A, hA, hX, hB⟩ :=
      (isBordered_of_isOfType o hg hS (Finset.singleton_nonempty p)).exists_isIdealTriangulation
    obtain rfl : n = 6 * g - 3 := by
      rw [← ncard_idealTriangulation_of_isOfType o hg hS p hX, Set.ncard_range_of_injective hA,
        Nat.card_fin]
    exact ⟨A, hA, hX, hB⟩
  · rcases hσ with rfl | rfl
    · exact hy.elim
    · exact ⟨hy, hy ▸ isPuncture_of_isOfType hS⟩
  · have hends := ends_eq_singleton (x := p)
    have hcomp : ∀ α β : TaggedArc (𝓡∂ 2) ({p} : Finset S), α.Compatible β →
        α.notched = β.notched := fun α β h => notched_eq_of_compatible hends h
    refine ⟨fun α => Set.subset_singleton_iff_eq.1 fun y hy => by
      simpa [hends] using (α.notched_subset hy).1, hcomp, fun U U' hadj α hα β hβ => ?_, ?_⟩
    · obtain ⟨γ, hγ⟩ : (U.1 ∩ U'.1).Nonempty := by
        obtain ⟨v, hv⟩ := Set.ncard_eq_one.1 hadj.1
        by_contra he
        have hU : U.1 = {v} := by
          refine (Set.Subset.antisymm ?_ Set.sdiff_subset).trans hv
          exact fun a ha => ⟨ha, fun ha' => he ⟨a, ha, ha'⟩⟩
        have hσ : v.notched ⊆ {y | y = p ∧ IsPuncture (𝓡∂ 2) ({p} : Finset S) y} := fun y hy =>
          ⟨by simpa [hends] using (v.notched_subset hy).1, (v.notched_subset hy).2⟩
        obtain ⟨e, η, -, -, hη, hrange⟩ := exists_tag_embedding hσ hp
        obtain ⟨W, hW⟩ := hrange U fun α hα => by rw [hU] at hα; rw [hα]
        have h1 : W.1.ncard = 1 := by
          rw [← Set.ncard_image_of_injective W.1 e.injective, ← hη W, hW, hU, Set.ncard_singleton]
        rw [ncard_idealTriangulation_of_isOfType o hg hS p W.2] at h1
        omega
      have hin : ∀ (W : {T : Set (TaggedArc (𝓡∂ 2) ({p} : Finset S)) //
          IsTaggedTriangulation T}) {δ}, δ ∈ W.1 → γ ∈ W.1 → δ.notched = γ.notched :=
        fun W δ h h' => by
          by_cases e : δ = γ
          · rw [e]
          · exact hcomp _ _ (W.2.1 h h' e)
      exact (hin U hα hγ.1).trans (hin U' hβ hγ.2).symm
    · obtain ⟨n, A, hA, hX, -⟩ :=
        (isBordered_of_isOfType o hg hS (Finset.singleton_nonempty p)).exists_isIdealTriangulation
      obtain ⟨G, C, _, _, _, E, _, _, _, q, cusp, ι, T, hT⟩ :=
        (isBordered_of_isOfType o hg hS (Finset.singleton_nonempty p)).exists_isPositiveLift
      have := T.isFareyAction
      obtain ⟨m, T₀, -⟩ := T.exists_liesOver
      classical
      exact connected_of_hasExchanges (hasExchanges_arc_of_oncePunctured T (arcOrbitEquiv T) hS
          (fun a b => (compatible_arcOrbit_iff T a b).symm) T₀.finite_edges) ⟨_, hX⟩
        fun X hX => by rw [ncard_idealTriangulation_of_isOfType o hg hS p hX]; omega
  · obtain ⟨G, C, _, _, _, E, _, _, _, q, cusp, ι, T, hT⟩ :=
      (isBordered_of_isOfType o hg hS (Finset.singleton_nonempty p)).exists_isPositiveLift
    have := T.isFareyAction
    classical
    refine ⟨hT.existsUnique_isSignedAdjacencyMatrix hinj hA, fun S₀ A₁ hA₁ hB => ?_⟩
    exact exists_iso_arcComplex T hS hinj hA hA₁
      ((hT.isSignedAdjacencyMatrix_iff hinj hA A₁.B).1 hB)

end MarkedSurface
