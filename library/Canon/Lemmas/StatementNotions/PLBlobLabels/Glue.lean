import Canon.Lemmas.StatementNotions.PLBlobLabels.Extend

/-!
# Labelled diagrams, gluings and disjoint unions

Fields that are glued, and fields that are united with a fixed field on another manifold, are
extended by the same field outside.  A function of two fields with labels gives a bilinear map if it
gives a linear map in each of them.

## Main results

* `PLBlob.LocalRelations.isExtension_glue`, `PLBlob.LocalRelations.isExtension_sum`.
* `PLBlob.LocalRelations.exists_lift₂`: bilinear maps.
-/

open Set Function PLTopology

universe w

noncomputable section

namespace PLBlob.LocalRelations

open SystemOfFields

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] {U : LocalRelations S K}

section Bilinear

variable {X Y : Manifold (n + 1)} {C : Set (S.Field X.boundary)} {C' : Set (S.Field Y.boundary)}
  {Q : Finset (Blob X)} {Q' : Finset (Blob Y)} {A : Type*} [AddCommGroup A] [Module K A]
  {f : S.Field X → (∀ b : Blob X, S.Field b.ball →₀ K) → S.Field Y →
    (∀ b : Blob Y, S.Field b.ball →₀ K) → A}

/-- The bilinear map given by a function of two fields with labels that is multilinear in both of
them. -/
theorem exists_lift₂ (hf : ∀ y u, U.IsDiagram C' Q' y u → U.IsMultilinear C Q fun x v => f x v y u)
    (hf' : ∀ x v, U.IsDiagram C Q x v → U.IsMultilinear C' Q' (f x v)) :
    ∃ g : U.Labels C Q →ₗ[K] U.Labels C' Q' →ₗ[K] A, ∀ x v y u, U.IsDiagram C Q x v →
      U.IsDiagram C' Q' y u → g (U.diagram C Q x v) (U.diagram C' Q' y u) = f x v y u := by
  classical
  have key (x v) : ∃ g : U.Labels C' Q' →ₗ[K] A, U.IsDiagram C Q x v → ∀ y u,
      U.IsDiagram C' Q' y u → g (U.diagram C' Q' y u) = f x v y u := by
    by_cases h : U.IsDiagram C Q x v
    · obtain ⟨g, hg⟩ := (hf' x v h).exists_lift
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose F hF using key
  obtain ⟨g, hg⟩ := IsMultilinear.exists_lift (U := U) (C := C) (Q := Q) (f := F) fun x v hx => by
    refine ⟨fun v' h => labels_hom_ext fun y u hy => ?_, fun t ht =>
      ⟨fun e => labels_hom_ext fun y u hy => ?_, ?_⟩⟩
    · rw [hF x v hx y u hy, hF x v' ⟨hx.1, fun t ht => h t ht ▸ hx.2 t ht⟩ y u hy]
      exact (hf y u hy x v hx).1 v' h
    · rw [hF x v hx y u hy, hF _ v (hx.replace ht e) y u hy]
      exact ((hf y u hy x v hx).2 t ht).1 e
    · refine ⟨⟨⟨fun w => F x (update v t w), fun a b => labels_hom_ext fun y u hy => ?_⟩,
        fun c a => labels_hom_ext fun y u hy => ?_⟩, fun _ => rfl⟩
      · obtain ⟨g, hg⟩ := ((hf y u hy x v hx).2 t ht).2
        dsimp only at hg
        rw [LinearMap.add_apply, hF _ _ (hx.update a.2) y u hy, hF _ _ (hx.update b.2) y u hy,
          hF _ _ (hx.update (a + b).2) y u hy, ← hg, ← hg, ← hg, map_add]
      · obtain ⟨g, hg⟩ := ((hf y u hy x v hx).2 t ht).2
        dsimp only [RingHom.id_apply] at hg ⊢
        rw [LinearMap.smul_apply, hF _ _ (hx.update a.2) y u hy,
          hF _ _ (hx.update (c • a).2) y u hy, ← hg, ← hg, map_smul]
  exact ⟨g, fun x v y u hx hy => by rw [hg x v hx, hF x v hx y u hy]⟩

end Bilinear

/-- Fields on `X` that are glued are extended by the same (empty) field outside. -/
theorem isExtension_glue {X W : Manifold (n + 1)} {h : GluingSequence X W}
    {C : Set (S.Field X.boundary)} {C' : Set (S.Field W.boundary)} {F : S.Field X → S.Field W}
    (hF : ∀ x, S.bd x ∈ C → S.Splits h (F x) x ∧ S.bd (F x) ∈ C') :
    U.IsExtension h.isPart_proj C C' ∅ 0 F where
  subset_closure b hb := absurd hb (Finset.notMem_empty b)
  label_eq_zero _ := rfl
  restricts x hx := (hF x hx).1.restricts_proj
  sameOutside x x' hx hb := (hF x hx).1.sameOutside (hF x' (hb ▸ hx)).1 hb
  bd_mem x hx := (hF x hx).2
  label_mem _ _ t ht := absurd ht.1 (Finset.notMem_empty t)
  isCut x hx _ _ hQ hR := hQ.push (hF x hx).1 fun b hb =>
    (hR b hb).resolve_right (Finset.notMem_empty b)

/-- Fields on `X` that are united with a labelled diagram on `Y`. -/
theorem isExtension_sum {X Y Z : Manifold (n + 1)} {i : X → Z} {j : Y → Z}
    (h : Manifold.IsSum i j) {C : Set (S.Field X.boundary)} {C' : Set (S.Field Y.boundary)}
    {C'' : Set (S.Field Z.boundary)} (hC : ∀ x y z, S.Restricts i z x → S.Restricts j z y →
      S.bd x ∈ C → S.bd y ∈ C' → S.bd z ∈ C'') {Q' : Finset (Blob Y)} {y : S.Field Y}
    {u : ∀ b : Blob Y, S.Field b.ball →₀ K} (hy : U.IsDiagram C' Q' y u) {F : S.Field X → S.Field Z}
    (hF : ∀ x, S.Restricts i (F x) x ∧ S.Restricts j (F x) y) :
    U.IsExtension h.isPart C C'' (Q'.map (Blob.pushEmb (IsSum.symm h).isPart).toEmbedding)
      (S.pushLabels j u) F := by
  have hO : ∀ b ∈ Q'.map (Blob.pushEmb (IsSum.symm h).isPart).toEmbedding,
      ∃ a ∈ Q', Blob.push (IsSum.symm h).isPart a = b := fun b hb => Finset.mem_map.1 hb
  refine ⟨fun b hb => ?_, fun b => ?_, fun x _ => (hF x).1, fun x x' _ hb => ?_, fun x hx =>
    hC x y _ (hF x).1 (hF x).2 hx hy.1.2, fun x hx t ht => ?_, fun x hx Q R hQ hR => ?_⟩
  · obtain ⟨a, -, rfl⟩ := hO b hb
    exact Blob.range_map_push_subset h a
  · exact pushLabels_eq_zero (IsSum.symm h).isPart fun a ha =>
      (Blob.not_le_push h.isPart (Blob.range_map_push_subset h a) b).1 ha.le
  · exact ⟨Y, Z, i, j, .homeo (.refl _), F x, F x', h, rfl, S.restricts_id _, S.restricts_id _,
      S.bd_eq_of_summands h (hF x).1 (hF x').1 (hF x).2 (hF x').2 hb rfl, y, (hF x).2, (hF x').2⟩
  · obtain ⟨a, ha, rfl⟩ := hO t ht.1
    rw [pushLabels_push, U.relOn_push _ (hF x).2 hy.1.1 ha]
    refine Submodule.mem_map_of_mem (hy.2 a ⟨ha, fun c hc hca => ?_⟩)
    exact (Blob.push_le_push_iff _).1 (ht.2 (Finset.mem_map.2 ⟨c, hc, rfl⟩)
      ((Blob.push_le_push_iff _).2 hca))
  · exact hQ.sum h hy.1.1 (hF x).1 (hF x).2 fun b hb => (hR b hb).imp_right (hO b)

end PLBlob.LocalRelations

end
