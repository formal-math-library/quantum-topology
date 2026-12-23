import Canon.Lemmas.StatementNotions.PLBlobLabels.Diagrams

/-!
# Labelled diagrams without blobs

## Main results

* `PLBlob.LocalRelations.exists_empty_equiv`: the labelled diagrams without blobs are the
  combinations of fields with the given boundary values.
-/

universe w

noncomputable section

namespace PLBlob.LocalRelations

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  (U : LocalRelations S K) (C : Set (S.Field X.boundary))

variable {U C} in
/-- A field is a diagram without blobs. -/
theorem isDiagram_empty {Q : Finset (Blob X)} (hQ : Q = ∅) {x : S.Field X}
    {v : ∀ b : Blob X, S.Field b.ball →₀ K} (hx : S.bd x ∈ C) : U.IsDiagram C Q x v := by
  subst hQ
  exact ⟨⟨⟨X, .homeo (.refl _), x, S.restricts_id x, by simp⟩, hx⟩, fun t ht => by simp at ht⟩

/-- The labelled diagrams without blobs are the combinations of fields with boundary value in
`C`. -/
theorem exists_empty_equiv : ∃ e : U.Labels C ∅ ≃ₗ[K] ({x : S.Field X // S.bd x ∈ C} →₀ K),
    ∀ x v, e (U.diagram C ∅ x.1 v) = Finsupp.single x 1 := by
  classical
  let s (x : {x : S.Field X // S.bd x ∈ C}) : {x : S.Field X // S.bd x ∈ C} →₀ K := .single x 1
  have hm : U.IsMultilinear C ∅ fun x _ => if h : S.bd x ∈ C then s ⟨x, h⟩ else 0 :=
    fun x v hx => ⟨fun _ _ => rfl, fun t ht => by simp at ht⟩
  obtain ⟨g, hg⟩ := hm.exists_lift
  have hgx (x : {x : S.Field X // S.bd x ∈ C}) (v) : g (U.diagram C ∅ x.1 v) = s x :=
    (hg x.1 v (isDiagram_empty rfl x.2)).trans (dif_pos x.2)
  let g' : ({x : S.Field X // S.bd x ∈ C} →₀ K) →ₗ[K] U.Labels C ∅ :=
    Finsupp.linearCombination K fun x => U.diagram C ∅ x.1 0
  have hg' (x : {x : S.Field X // S.bd x ∈ C}) : g' (s x) = U.diagram C ∅ x.1 0 :=
    (Finsupp.linearCombination_single ..).trans (one_smul ..)
  refine ⟨.ofLinearMap g g' (Finsupp.lhom_ext' fun x => LinearMap.ext_ring <|
    (congrArg g (hg' x)).trans (hgx x 0)) <| LinearMap.ext fun y => LinearMap.congr_fun
      (labels_hom_ext (f := g' ∘ₗ g) (g := .id) fun x v hx => ?_) y, hgx⟩
  exact (congrArg g' (hgx ⟨x, hx.1.2⟩ v)).trans <| (hg' ⟨x, hx.1.2⟩).trans <|
    diagram_congr fun t ht => by simp at ht

end PLBlob.LocalRelations

end
