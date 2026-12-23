/-
Surfaces with equal piece coordinates are normally isotopic.
-/
import Canon.Lemmas.NormalSurface.Skeleton.Descent
import Canon.Lemmas.NormalSurface.Skeleton.FaceIsotopy
import Canon.Lemmas.NormalSurface.Skeleton.PieceLayout
import Canon.Lemmas.NormalSurface.Skeleton.TraceComponents

/-!
# Normal isotopy of surfaces with equal coordinates

The edges are moved by their natural isotopies, which agree on glued edges.  On one face of each
glued pair an isotopy extends them and carries the arcs of the one surface onto those of the
other; on the partner it is the same isotopy relabelled.  The family so given on the boundary of
each tetrahedron carries the circles of the one surface onto those of the other, so it extends
over the tetrahedron, carrying pieces to pieces.

## Main results

* `TetrahedralGluing.HasPieceCoordinates.isNormallyIsotopic`: the isotopy.
-/

open Set NormalSurface

namespace TetrahedralGluing

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The two sides of glued faces have the same points of a set of the glued space. -/
theorem permPoint_mem_tetrahedronPart_iff (S : Set g.space) {t : τ} {a : Fin 4}
    {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ faceSet a) :
    permPoint (g.vertexMap (t, a)) x ∈ g.tetrahedronPart (g.partner (t, a)).1 S ↔
      x ∈ g.tetrahedronPart t S :=
  iff_of_eq (congrArg (· ∈ S) (Quot.sound ((g.glued_iff ⟨t, x⟩
    ⟨(g.partner (t, a)).1, permPoint (g.vertexMap (t, a)) x⟩).2 ⟨a, hx, rfl, rfl⟩)).symm)

/-- The part on the partner face is the relabelled part. -/
theorem tetrahedronPart_inter_faceSet_partner (S : Set g.space) (t : τ) (a : Fin 4) :
    g.tetrahedronPart (g.partner (t, a)).1 S ∩ faceSet (g.partner (t, a)).2 =
      permPoint (g.vertexMap (t, a)) '' (g.tetrahedronPart t S ∩ faceSet a) := by
  rw [← g.vertexMap_self (t, a)]
  ext y
  obtain ⟨x, rfl⟩ := (permPoint (g.vertexMap (t, a))).surjective y
  rw [(permPoint _).injective.mem_set_image, mem_inter_iff, mem_inter_iff,
    permPoint_mem_faceSet_iff]
  exact and_congr_left fun hx => g.permPoint_mem_tetrahedronPart_iff S hx

variable {g}

/-- A surface with piece coordinates meets each face in a layout of arcs. -/
theorem HasPieceCoordinates.exists_isArcLayout {S : Set g.space} {x : τ × Fin 10 → ℕ}
    (h : g.HasPieceCoordinates S x) (f : τ × Fin 4) :
    ∃ L, IsArcLayout f.2 (fun b => arcSum x f b) L ∧
      layoutUnion (fun b => arcSum x f b) L = g.tetrahedronPart f.1 S ∩ faceSet f.2 := by
  obtain ⟨D, hD, hd, hpart⟩ := h f.1
  rw [hpart]
  exact exists_isArcLayout_pieces hD hd f.2

/-- **Surfaces with equal piece coordinates are normally isotopic.** -/
theorem HasPieceCoordinates.isNormallyIsotopic {S S' : Set g.space} {x : τ × Fin 10 → ℕ}
    (h : g.HasPieceCoordinates S x) (h' : g.HasPieceCoordinates S' x) :
    g.IsNormallyIsotopic S S' := by
  classical
  let Z : τ → Set (stdSimplex ℝ (Fin 4)) := fun t => g.tetrahedronPart t S
  let Z' : τ → Set (stdSimplex ℝ (Fin 4)) := fun t => g.tetrahedronPart t S'
  let e (t : τ) : unitInterval → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) :=
    fun s => skeletonMap (Z t) (Z' t) (s : ℝ)
  let P (f : τ × Fin 4) (Φ : unitInterval → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)) : Prop :=
    IsFaceFamily f.2 (e f.1) Φ ∧ (∀ y ∈ faceSet f.2, Φ 0 y = y) ∧
      Φ 1 '' (Z f.1 ∩ faceSet f.2) = Z' f.1 ∩ faceSet f.2
  let C (f : τ × Fin 4) (Φ Ψ : unitInterval → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)) :
      Prop :=
    ∀ s, ∀ y ∈ faceSet f.2,
      Ψ s (permPoint (g.vertexMap f) y) = permPoint (g.vertexMap f) (Φ s y)
  obtain ⟨Φ, hΦ⟩ := exists_paired g.partner g.partner_partner g.partner_ne (P := P) (C := C)
    (fun f => by
      obtain ⟨L, hL, hu⟩ := h.exists_isArcLayout f
      obtain ⟨L', hL', hu'⟩ := h'.exists_isArcLayout f
      exact exists_faceIsotopy hL hL' hu hu' (h.cornerPoint_notMem f.1) (h'.cornerPoint_notMem f.1))
    (fun f Φ₀ => by
      obtain ⟨t, a⟩ := f
      rintro ⟨hfam, h0, h1⟩
      refine ⟨transportFamily (g.vertexMap (t, a)) Φ₀, ⟨?_, fun y hy => ?_, ?_⟩, fun s y _ => ?_⟩
      · rw [← g.vertexMap_self (t, a)]
        refine hfam.transport _ fun s y hy => ?_
        obtain ⟨b, c, hba, hca, hbc, hye⟩ := exists_edge_of_mem_faceBoundary hy
        exact skeletonMap_permPoint (Z t) (Z' t) (g.vertexMap (t, a)) hbc s.2
          (fun z hz => g.permPoint_mem_tetrahedronPart_iff S (edgeOf_subset_faceSet hba hca hz))
          (fun z hz => g.permPoint_mem_tetrahedronPart_iff S' (edgeOf_subset_faceSet hba hca hz))
          hye
      · rw [← g.vertexMap_self (t, a)] at hy
        obtain ⟨z, rfl⟩ := (permPoint (g.vertexMap (t, a))).surjective y
        rw [transportFamily, Homeomorph.symm_apply_apply,
          h0 z ((permPoint_mem_faceSet_iff _ z a).1 hy)]
      · simp only [Z, Z', g.tetrahedronPart_inter_faceSet_partner, ← h1, image_image,
          transportFamily, Homeomorph.symm_apply_apply]
      · simp only [transportFamily, Homeomorph.symm_apply_apply])
    (fun f Φ₀ Ψ hC s y hy => by
      obtain ⟨z, rfl⟩ := (permPoint (g.vertexMap f)).surjective y
      rw [← g.vertexMap_self f, permPoint_mem_faceSet_iff] at hy
      rw [g.vertexMap_partner, permPoint_inv, permPoint_inv, hC s z hy,
        Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply])
  choose b hbΦ hbbij hbz using fun t => exists_boundaryFamily (e := e t)
    (Φ := fun a => Φ (t, a)) fun a => (hΦ (t, a)).1.1
  choose D hD hd hpart using h
  choose D' hD' hd' hpart' using h'
  have hSB : ∀ W : Set (stdSimplex ℝ (Fin 4)), W ∩ simplexBoundary = ⋃ a, W ∩ faceSet a :=
    fun W => by ext y; simp [simplexBoundary, faceSet]
  have hb1 : ∀ t, (fun y => b t (1, y)) '' (⋃ p, D t p ∩ simplexBoundary) =
      ⋃ p, D' t p ∩ simplexBoundary := fun t => by
    rw [← iUnion_inter, ← iUnion_inter, ← hpart, ← hpart', hSB, hSB, image_iUnion]
    refine iUnion_congr fun a => ?_
    rw [show g.tetrahedronPart t S' ∩ faceSet a = Z' t ∩ faceSet a from rfl, ← (hΦ (t, a)).1.2.2]
    exact image_congr fun y hy => hbΦ t a 1 y hy.2
  have hcl : IsClosed simplexBoundary := by
    rw [show simplexBoundary = ⋃ a, faceSet a by ext y; simp [simplexBoundary, faceSet]]
    exact isClosed_iUnion_of_finite fun a =>
      isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const
  have hcomp : ∀ {Q : Set (stdSimplex ℝ (Fin 4))}, IsNormalDisc Q ∨ IsOctagon Q →
      IsCompact (Q ∩ simplexBoundary) := fun {Q} hQ => by
    obtain ⟨A, B, hcut, -, -⟩ := hQ.elim IsNormalDisc.isGoodCut IsOctagon.isGoodCut
    exact hcut.disc.isCompact.inter_right hcl
  have hσ : ∀ t, ∃ σ : (Σ k, Fin (x (t, k))) ≃ (Σ k, Fin (x (t, k))), ∀ p,
      (fun y => b t (1, y)) '' (D t p ∩ simplexBoundary) = D' t (σ p) ∩ simplexBoundary :=
    fun t => by
      refine exists_equiv_image_eq (fun p => hcomp (isNormalDisc_or_isOctagon (hD t p)))
        (fun p => isConnected_inter_simplexBoundary (isNormalDisc_or_isOctagon (hD t p)))
        (fun p => hcomp (isNormalDisc_or_isOctagon (hD' t p)))
        (fun p => isConnected_inter_simplexBoundary (isNormalDisc_or_isOctagon (hD' t p)))
        (fun p q hpq => (hd t hpq).mono inter_subset_left inter_subset_left)
        (fun p q hpq => (hd' t hpq).mono inter_subset_left inter_subset_left)
        ((b t).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        ((hbbij t 1).injOn.mono (iUnion_subset fun p => inter_subset_right)) (hb1 t)
  choose σ hσ using hσ
  choose H hHc hH0 hHf hHb hH1 using fun t => exists_isotopy_extend (D := D t)
    (D' := fun p => D' t (σ t p)) (hd t) (fun p q hpq => hd' t ((σ t).injective.ne hpq))
    (fun p => isNormalDisc_or_isOctagon (hD t p))
    (fun p => isNormalDisc_or_isOctagon (hD' t (σ t p))) (b t) (hbbij t) (hbz t)
    (fun y ⟨a, ha⟩ => (hbΦ t a 0 y ha).trans ((hΦ (t, a)).1.2.1 y ha)) (hσ t)
  refine g.isNormallyIsotopic_of_compatible H hHc hH0 hHf (fun t a s y hy => ?_) fun t => ?_
  · have hy' : permPoint (g.vertexMap (t, a)) y ∈ faceSet (g.partner (t, a)).2 := by
      rw [← g.vertexMap_self (t, a)]
      exact (permPoint_mem_faceSet_iff _ y a).2 hy
    rw [hHb (g.partner (t, a)).1 s _ ⟨_, hy'⟩, hHb t s y ⟨a, hy⟩, hbΦ _ _ s _ hy',
      hbΦ t a s y hy]
    exact (hΦ (t, a)).2 s y hy
  · rw [hpart, hpart', image_iUnion]
    simp only [hH1]
    exact (σ t).surjective.iUnion_comp fun p => D' t p

end TetrahedralGluing
