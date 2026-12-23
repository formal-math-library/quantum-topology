/-
The class in the skein algebra of a subset of the interior of a surface.
-/
import Canon.Skein.CurveClass
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Classes of subsets of the interior of a surface

The class `Skein.curveClass o R A C` of a subset `C` of a surface is the class of the vertical
band over the inward copy `Skein.inwardCopy I C` of `C`.  A subset of the interior of the surface
is its own inward copy, so its class is the class of the vertical band over the subset itself.

## Main results

* `Skein.inwardCopy_of_forall_isInteriorPoint`, `Skein.inwardCopy_of_boundaryless`: a subset of
  the interior is its own inward copy.
* `Skein.inwardCopy_of_not_link`: so is a subset that is not the union of the components of a
  link.
* `Skein.exists_isInwardPush_inwardCopy_eq`: in the remaining case the inward copy is the image
  of the subset at the end of an inward push.
* `Skein.curveClass_of_forall_isInteriorPoint`, `Skein.curveClass_of_boundaryless`,
  `Skein.curveClass_of_exists_bands`, `Skein.curveClass_eq_mk_of_coe_eq`: the class of a subset
  of the interior.
-/

open scoped Manifold ContDiff

namespace Skein

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A subset of the interior of the surface is its own inward copy. -/
theorem inwardCopy_of_forall_isInteriorPoint {C : Set F} (hC : ∀ x ∈ C, I.IsInteriorPoint x) :
    inwardCopy I C = C := by
  unfold inwardCopy
  rw [dif_neg]
  rintro ⟨⟨x, hx, hnx⟩, -⟩
  exact hnx (hC x hx)

/-- On a surface without boundary every subset is its own inward copy. -/
@[simp]
theorem inwardCopy_of_boundaryless [BoundarylessManifold I F] (C : Set F) :
    inwardCopy I C = C :=
  inwardCopy_of_forall_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint

/-- A subset that is not the union of the components of a link is its own inward copy. -/
theorem inwardCopy_of_not_link {C : Set F}
    (hC : ¬ ∃ (n : ℕ) (K : Knot.Link I F n), K.carrier = C) : inwardCopy I C = C := by
  unfold inwardCopy
  rw [dif_neg]
  rintro ⟨-, h, -⟩
  exact hC h

/-- The inward copy of a link that meets the boundary and has an inward push is the image of the
link at the end of some inward push. -/
theorem exists_isInwardPush_inwardCopy_eq {C : Set F} (hb : ∃ x ∈ C, ¬ I.IsInteriorPoint x)
    (hK : ∃ (n : ℕ) (K : Knot.Link I F n), K.carrier = C)
    (hΦ : ∃ Φ : ℝ → F → F, IsInwardPush I C Φ) :
    ∃ Φ : ℝ → F → F, IsInwardPush I C Φ ∧ inwardCopy I C = Φ 1 '' C := by
  have h : (∃ x ∈ C, ¬ I.IsInteriorPoint x) ∧
      (∃ (n : ℕ) (K : Knot.Link I F n), K.carrier = C) ∧
      ∃ Φ : ℝ → F → F, IsInwardPush I C Φ := ⟨hb, hK, hΦ⟩
  refine ⟨h.2.2.choose, h.2.2.choose_spec, ?_⟩
  unfold inwardCopy
  rw [dif_pos h]

/-- The inward copy of the empty set is empty. -/
@[simp]
theorem inwardCopy_empty : inwardCopy I (∅ : Set F) = ∅ :=
  inwardCopy_of_forall_isInteriorPoint fun _ hx => hx.elim

end Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of a subset `C` of the interior of the surface is the class of the framed link
`C × [-1, 1]`, or of the empty link if this set is no framed link. -/
theorem curveClass_of_forall_isInteriorPoint [T2Space F] {C : Set F}
    (hC : ∀ x ∈ C, I.IsInteriorPoint x) :
    curveClass o R A C = SkeinModule.mk (thickenedOrientation o) R A
      (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (C ×ˢ Set.Icc (-1 : ℝ) 1)) := by
  unfold curveClass
  rw [inwardCopy_of_forall_isInteriorPoint hC]

/-- On a surface without boundary the class of a subset `C` is the class of the framed link
`C × [-1, 1]`, or of the empty link if this set is no framed link. -/
theorem curveClass_of_boundaryless [T2Space F] [BoundarylessManifold I F] (C : Set F) :
    curveClass o R A C = SkeinModule.mk (thickenedOrientation o) R A
      (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (C ×ˢ Set.Icc (-1 : ℝ) 1)) :=
  curveClass_of_forall_isInteriorPoint o R A fun _ _ => BoundarylessManifold.isInteriorPoint

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A subset `C` of the surface over which the band `C × [-1, 1]` is swept out by bands of the
thickened surface lies in the interior of the surface. -/
theorem isInteriorPoint_of_prod_Icc_eq_bandSet {C : Set F} {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hC : C ×ˢ Set.Icc (-1 : ℝ) 1 = bandSet b) {x : F}
    (hx : x ∈ C) : I.IsInteriorPoint x := by
  have hmem : (x, (0 : ℝ)) ∈ bandSet b := by
    rw [← hC]
    exact ⟨hx, by norm_num, by norm_num⟩
  obtain ⟨i, s, t, ht, he⟩ := hmem
  have h := hb.2.2.2.2 i s t ht
  rw [he] at h
  exact isInteriorPoint_prod_real_iff.1 h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A subset `C` of the surface over which the band `C × [-1, 1]` is a framed link of the
thickened surface lies in the interior of the surface. -/
theorem forall_isInteriorPoint_of_exists_framedLink {C : Set F}
    (h : ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = C ×ˢ Set.Icc (-1 : ℝ) 1) :
    ∀ x ∈ C, I.IsInteriorPoint x := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨n, b, hb, hset⟩ := L.exists_bands
  exact fun x hx => isInteriorPoint_of_prod_Icc_eq_bandSet hb (hL ▸ hset) hx

/-- The class of a subset `C` of the surface over which the band `C × [-1, 1]` is swept out by
bands of the thickened surface is the class of this band. -/
theorem curveClass_of_exists_bands [T2Space F] {C : Set F}
    (h : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ),
      IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b ∧ C ×ˢ Set.Icc (-1 : ℝ) 1 = bandSet b) :
    curveClass o R A C = SkeinModule.mk (thickenedOrientation o) R A
      (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (C ×ˢ Set.Icc (-1 : ℝ) 1)) := by
  obtain ⟨n, b, hb, hC⟩ := h
  exact curveClass_of_forall_isInteriorPoint o R A
    fun x hx => isInteriorPoint_of_prod_Icc_eq_bandSet hb hC hx

/-- The class of a subset `C` of the surface is the class of every framed link with underlying
set `C × [-1, 1]`. -/
theorem curveClass_eq_mk_of_coe_eq [T2Space F] {C : Set F} {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = C ×ˢ Set.Icc (-1 : ℝ) 1) :
    curveClass o R A C = SkeinModule.mk (thickenedOrientation o) R A L := by
  obtain ⟨n, b, hb, hset⟩ := L.exists_bands
  have hC : C ×ˢ Set.Icc (-1 : ℝ) 1 = bandSet b := hL ▸ hset
  rw [curveClass_of_forall_isInteriorPoint o R A
    fun x hx => isInteriorPoint_of_prod_Icc_eq_bandSet hb hC hx, ← hL, FramedLink.ofSet_coe]

end Skein
