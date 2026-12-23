import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Glue

/-!
# Maps on the exterior of a cable, glued from the two parts

A map on the exterior of the companion and a map on the cable space that agree on the boundary
torus of the companion form one map on the exterior of the cable.

## Main results

* `Canon.CableSurface.exists_glue`
* `Canon.CableSurface.eq_of_parts`
-/

noncomputable section

open Set Topology

namespace Canon.CableSurface

variable {X : Type} [TopologicalSpace X] {τ : SolidTorus → X} {p : ℤ} {q : ℕ}
  {f : Circle × ℂ → X} (hf : IsOpenEmbedding f) (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2))
  (hq : 1 ≤ q) (hpq : IsCoprime p (q : ℤ))

/-- Two maps on the exterior of the cable that agree on both parts are equal. -/
theorem eq_of_parts {Z : Type*} {g g' : knotExterior (cableTube τ p q hq) → Z}
    (h₁ : ∀ m, g (fromCompanion hq m) = g' (fromCompanion hq m))
    (h₂ : ∀ y, g (fromSpace hf hfτ hq hpq y) = g' (fromSpace hf hfτ hq hpq y)) : g = g' := by
  funext x
  rcases (range_union_range hf hfτ hq hpq).ge (mem_univ x) with ⟨m, rfl⟩ | ⟨y, rfl⟩
  exacts [h₁ m, h₂ y]

/-- Maps on the two parts that agree on the boundary torus of the companion glue, also with a
parameter. -/
theorem exists_glue [T2Space X] [CompactSpace X] (hτ : IsTube τ) {W Z : Type*}
    [TopologicalSpace W] [TopologicalSpace Z] (gX : C(W × knotExterior τ, Z))
    (gC : C(W × space p q, Z))
    (h : ∀ w (z : Torus) (y : space p q), y.1 = (z.1, (z.2 : ℂ)) →
      gX (w, hτ.isTubeFamily.boundaryTorus () z) = gC (w, y)) :
    ∃ g : C(W × knotExterior (cableTube τ p q hq), Z),
      (∀ w m, g (w, fromCompanion hq m) = gX (w, m)) ∧
        ∀ w y, g (w, fromSpace hf hfτ hq hpq y) = gC (w, y) := by
  classical
  set ιX := fromCompanion (τ := τ) (p := p) (q := q) hq
  set ιC := fromSpace hf hfτ hq hpq
  have hιX : IsEmbedding ιX := isEmbedding_fromCompanion _
  have hιC : IsEmbedding ιC := isEmbedding_fromSpace hf hfτ _ hpq
  let G : W × knotExterior (cableTube τ p q hq) → Z := fun x =>
    if h : (x.2 : X) ∈ knotExterior τ then gX (x.1, ⟨x.2, h⟩)
    else gC (x.1, ((range_union_range hf hfτ hq hpq).ge (mem_univ x.2)).resolve_left
      (fun ⟨m, hm⟩ => h (hm ▸ m.2)) |>.choose)
  have hX : ∀ w m, G (w, ιX m) = gX (w, m) := fun w m => dif_pos m.2
  have hC : ∀ w y, G (w, ιC y) = gC (w, y) := fun w y => by
    by_cases hy : (ιC y : X) ∈ knotExterior τ
    · obtain ⟨z, hz, hm⟩ := exists_torus_of_eq hτ hf hfτ hq hpq
        (m := ⟨ιC y, hy⟩) (y := y) (Subtype.ext rfl)
      refine (dif_pos (c := (ιC y : X) ∈ knotExterior τ) hy).trans ?_
      rw [← h w z y hz, ← hm]
    · refine (dif_neg (c := (ιC y : X) ∈ knotExterior τ) hy).trans ?_
      generalize_proofs hex
      rw [hιC.injective hex.choose_spec]
  have hXc : IsClosed (range ιX) := by
    have : CompactSpace (knotExterior τ) :=
      isCompact_iff_compactSpace.1 hτ.isClosed_knotExterior.isCompact
    exact (isCompact_range hιX.continuous).isClosed
  have hpart : ∀ {A : Type _} [TopologicalSpace A] {ι : A → knotExterior (cableTube τ p q hq)}
      (g : C(W × A, Z)), IsEmbedding ι → (∀ w a, G (w, ι a) = g (w, a)) →
      ContinuousOn G (univ ×ˢ range ι) := fun {A} _ {ι} g hι hg => by
    have he : IsEmbedding (Prod.map (id : W → W) ι) := IsEmbedding.id.prodMap hι
    rw [← range_id, ← range_prodMap, ← image_univ, he.continuousOn_image_iff, continuousOn_univ,
      show G ∘ Prod.map id ι = g from funext fun x => hg x.1 x.2]
    exact g.continuous
  have hcont : Continuous G := by
    rw [← continuousOn_univ, ← univ_prod_univ, ← range_union_range hf hfτ hq hpq, prod_union]
    exact (hpart gX hιX hX).union_of_isClosed (hpart gC hιC hC) (isClosed_univ.prod hXc)
      (isClosed_univ.prod (isCompact_range hιC.continuous).isClosed)
  exact ⟨⟨G, hcont⟩, hX, hC⟩

end Canon.CableSurface

end
