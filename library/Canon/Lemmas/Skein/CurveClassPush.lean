/-
Inward pushes of a surface and the classes of curves that meet its boundary.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Manifold.InwardPush
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.LinkPush

/-!
# Classes of curves and inward pushes

The class `Skein.curveClass o R A C` of a link `C` of a surface that meets the boundary is the
class of the vertical band over the image of `C` at the end of an inward push.  This file proves
that the value does not depend on the push.

## Main results

* `Skein.isInwardPush_id_iff`: the constant family of identity maps is an inward push exactly
  for the subsets of the interior.
* `Skein.exists_isInwardPush`, `Skein.exists_isInwardPush_link`: every compact subset of a
  Hausdorff surface, in particular every link, has an inward push.
* `Skein.exists_link_curveClass_eq_mk`: the class of a link of a Hausdorff surface is the class
  of a vertical framed link over a link in the interior.
* `Skein.curveClass_eq_of_smooth_link_family`: on a Hausdorff surface, the links of a smooth
  family have the same class, on the boundary or not.
* `Skein.curveClass_eq_mk_ofSet_image`: for a link `K` of the surface, in the interior or not,
  and every inward push `Φ` of it, the class of `K.carrier` is the class of the vertical band
  over `Φ 1 '' K.carrier`.
* `Skein.curveClass_eq_curveClass_image`: the class of `K.carrier` is the class of its image at
  the end of an inward push.
* `Skein.curveClass_eq_one_of_not_link`: a subset which meets the boundary and is not a link
  has the class of the empty link.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-! ### Inward pushes -/

/-- Each map of an inward push is smooth. -/
theorem IsInwardPush.contMDiff_apply {C : Set F} {Φ : ℝ → F → F} (hΦ : IsInwardPush I C Φ)
    (u : ℝ) : ContMDiff I I ∞ (Φ u) :=
  hΦ.1.comp (contMDiff_const.prodMk contMDiff_id)

/-- The end `Φ 1` of an inward push of `C` maps the points of `C` to interior points. -/
theorem IsInwardPush.isInteriorPoint_one {C : Set F} {Φ : ℝ → F → F}
    (hΦ : IsInwardPush I C Φ) {x : F} (hx : x ∈ C) : I.IsInteriorPoint (Φ 1 x) :=
  hΦ.2.2.2 1 (right_mem_Ioc.2 zero_lt_one) x hx

/-- For positive times up to `1`, the maps of an inward push of `C` send the points of `C` and
the interior points of the surface to interior points. -/
theorem IsInwardPush.mapsTo_interior {C : Set F} {Φ : ℝ → F → F} (hΦ : IsInwardPush I C Φ)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : MapsTo (Φ u) (C ∪ I.interior F) (I.interior F) := by
  rintro x (hx | hx)
  · exact hΦ.2.2.2 u hu x hx
  · exact (hΦ.2.2.1 u (Ioc_subset_Icc_self hu)).2.2 x hx

/-- An inward push of a set is an inward push of each of its subsets. -/
theorem IsInwardPush.mono {C C' : Set F} {Φ : ℝ → F → F} (hΦ : IsInwardPush I C Φ)
    (h : C' ⊆ C) : IsInwardPush I C' Φ :=
  ⟨hΦ.1, hΦ.2.1, hΦ.2.2.1, fun u hu x hx => hΦ.2.2.2 u hu x (h hx)⟩

/-- The constant family of identity maps is an inward push of a set `C` exactly when all points
of `C` are interior points: a set which meets the boundary has to be moved. -/
theorem isInwardPush_id_iff {C : Set F} :
    IsInwardPush I C (fun (_ : ℝ) (x : F) => x) ↔ ∀ x ∈ C, I.IsInteriorPoint x := by
  constructor
  · intro h x hx
    exact h.2.2.2 1 (right_mem_Ioc.2 zero_lt_one) x hx
  · intro hC
    refine ⟨contMDiff_snd, fun _ => rfl, fun u _ => ⟨fun _ _ h => h, fun x => ?_, fun _ hx => hx⟩,
      fun _ _ x hx => hC x hx⟩
    have h : mfderiv I I (fun x : F => x) x = ContinuousLinearMap.id ℝ (TangentSpace I x) :=
      mfderiv_id
    rw [h]
    exact fun _ _ h => h

/-- On a manifold without boundary, the constant family of identity maps is an inward push of
every set. -/
theorem isInwardPush_id [BoundarylessManifold I F] (C : Set F) :
    IsInwardPush I C fun (_ : ℝ) (x : F) => x :=
  isInwardPush_id_iff.2 fun _ _ => BoundarylessManifold.isInteriorPoint

/-- The image of a link at the end of an inward push of it is a link in the interior. -/
theorem IsInwardPush.exists_link_image [IsManifold I ∞ F] [T2Space F] (K : Knot.Link I F n)
    {Φ : ℝ → F → F} (hΦ : IsInwardPush I K.carrier Φ) :
    ∃ K' : Knot.Link I F n, K'.carrier = Φ 1 '' K.carrier ∧
      ∀ i t, I.IsInteriorPoint (K' i t) :=
  ⟨K.map (Φ 1) (hΦ.contMDiff_apply 1) (hΦ.2.2.1 1 (right_mem_Icc.2 zero_le_one)).1
      (hΦ.2.2.1 1 (right_mem_Icc.2 zero_le_one)).2.1,
    Knot.Link.carrier_map _ _ _ _ _,
    fun i t => hΦ.isInteriorPoint_one (mem_iUnion.2 ⟨i, mem_range_self t⟩)⟩

/-- **Existence of inward pushes.**  Every compact subset of a Hausdorff manifold with boundary
or corners, modelled on a finite-dimensional space, has an inward push. -/
theorem exists_isInwardPush [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] {C : Set F}
    (hC : IsCompact C) : ∃ Φ : ℝ → F → F, IsInwardPush I C Φ := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := Manifold.exists_inward_push (I := I) hC
  exact ⟨φ, h1, h2, fun u _ => h3 u, fun u hu => h4 u hu.1⟩

/-- Every link of a Hausdorff surface has an inward push. -/
theorem exists_isInwardPush_link [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F]
    (K : Knot.Link I F n) : ∃ Φ : ℝ → F → F, IsInwardPush I K.carrier Φ :=
  exists_isInwardPush K.isCompact_carrier

/-! ### The class of a link that meets the boundary -/

section Class

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] (o : Manifold.Orientation I F)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **The class of a link of the surface does not depend on the inward push.**  For a link `K`
of the surface, lying in the interior or meeting the boundary, and every inward push `Φ` of it,
the class of `K.carrier` is the class of the vertical band over the image `Φ 1 '' K.carrier`. -/
theorem curveClass_eq_mk_ofSet_image [T2Space F] (K : Knot.Link I F n) {Φ : ℝ → F → F}
    (hΦ : IsInwardPush I K.carrier Φ) :
    curveClass o R A K.carrier = SkeinModule.mk (thickenedOrientation o) R A
      (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) ((Φ 1 '' K.carrier) ×ˢ Icc (-1 : ℝ) 1)) := by
  have hi : ∀ {Ψ : ℝ → F → F}, IsInwardPush I K.carrier Ψ → ∀ u ∈ Icc (0 : ℝ) 1,
      Function.Injective (Ψ u) ∧ ∀ x, Function.Injective (mfderiv I I (Ψ u) x) :=
    fun hΨ u hu => ⟨(hΨ.2.2.1 u hu).1, (hΨ.2.2.1 u hu).2.1⟩
  by_cases hb : ∃ x ∈ K.carrier, ¬ I.IsInteriorPoint x
  · obtain ⟨Ψ, hΨ, hcopy⟩ := exists_isInwardPush_inwardCopy_eq hb ⟨n, K, rfl⟩ ⟨Φ, hΦ⟩
    unfold curveClass
    rw [hcopy]
    exact SkeinModule.mk_ofSet_image_eq_image_of_push _ R A K hΨ.1 hΨ.2.1 (hi hΨ)
      (fun _ hu => hΨ.mapsTo_interior hu) hΦ.1 hΦ.2.1 (hi hΦ)
      (fun _ hu => hΦ.mapsTo_interior hu) (by norm_num)
  · have hint : ∀ i t, I.IsInteriorPoint (K i t) := by
      intro i t
      by_contra hbd
      exact hb ⟨K i t, mem_iUnion.2 ⟨i, mem_range_self t⟩, hbd⟩
    rw [curveClass_of_forall_isInteriorPoint o R A (C := K.carrier)]
    · exact SkeinModule.mk_ofSet_eq_image_of_push _ R A hΦ.1 hΦ.2.1 (hi hΦ)
        (fun u hu x hx => hΦ.mapsTo_interior hu (Or.inr hx)) K hint (by norm_num)
    · rintro x hx
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact hint i t

/-- The class of a link of the surface is the class of its image at the end of any inward push
of it: a system of curves and the parallel system pushed into the interior have the same
class. -/
theorem curveClass_eq_curveClass_image [T2Space F] (K : Knot.Link I F n) {Φ : ℝ → F → F}
    (hΦ : IsInwardPush I K.carrier Φ) :
    curveClass o R A K.carrier = curveClass o R A (Φ 1 '' K.carrier) := by
  rw [curveClass_eq_mk_ofSet_image o R A K hΦ,
    curveClass_of_forall_isInteriorPoint o R A (C := Φ 1 '' K.carrier)]
  rintro _ ⟨x, hx, rfl⟩
  exact hΦ.isInteriorPoint_one hx

/-- **The class of a link is the class of a framed link.**  For every link `K` of a Hausdorff
surface, lying in the interior or meeting the boundary, there are a link `K'` in the interior of
the surface, the image of `K` at the end of an inward push, and a framed link `L` of the
thickened surface with underlying set `K'.carrier × [-1, 1]`, such that the class of `K.carrier`
is the class of `L`: the value at a link is never a default. -/
theorem exists_link_curveClass_eq_mk [T2Space F] (K : Knot.Link I F n) :
    ∃ (Φ : ℝ → F → F) (K' : Knot.Link I F n) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
      IsInwardPush I K.carrier Φ ∧ K'.carrier = Φ 1 '' K.carrier ∧
        (∀ i t, I.IsInteriorPoint (K' i t)) ∧
        (L : Set (F × ℝ)) = K'.carrier ×ˢ Icc (-1 : ℝ) 1 ∧
        curveClass o R A K.carrier = SkeinModule.mk (thickenedOrientation o) R A L := by
  obtain ⟨Φ, hΦ⟩ := exists_isInwardPush_link K
  obtain ⟨K', hK', hint⟩ := hΦ.exists_link_image K
  obtain ⟨L, hL⟩ := exists_framedLink_carrier_prod_Icc K' hint (a := -1) (b := 1) (by norm_num)
  refine ⟨Φ, K', L, hΦ, hK', hint, hL, ?_⟩
  rw [curveClass_eq_mk_ofSet_image o R A K hΦ, ← hK', ← hL, FramedLink.ofSet_coe]

/-- **Isotopic links have the same class, on the boundary or not.**  Let `Φ u`, `u` real, be
links of a Hausdorff surface depending smoothly on `u`; they may lie on the boundary, cross it or
leave it.  Then `(Φ 0).carrier` and `(Φ 1).carrier` have the same class: one inward push of the
compact set swept out by the links `Φ u`, `0 ≤ u ≤ 1`, moves the whole family into the interior,
where the vertical framed links over it are isotopic. -/
theorem curveClass_eq_of_smooth_link_family [T2Space F] {Φ : ℝ → Knot.Link I F n}
    (hΦ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) :
    curveClass o R A (Φ 0).carrier = curveClass o R A (Φ 1).carrier := by
  -- the compact set swept out by the family
  set S : Set F := ⋃ i, (fun p : ℝ × ℝ => Φ p.1 i p.2) '' (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi))
    with hS
  have hScomp : IsCompact S :=
    isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image (hΦ i).continuous
  have hsub : ∀ u ∈ Icc (0 : ℝ) 1, (Φ u).carrier ⊆ S := by
    intro u hu x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [(Φ u).range_eq_image_Icc i] at hi
    obtain ⟨t, ht, rfl⟩ := hi
    exact mem_iUnion.2 ⟨i, (u, t), ⟨hu, ht⟩, rfl⟩
  obtain ⟨Ψ, hΨ⟩ := exists_isInwardPush (I := I) hScomp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hΨ1 := hΨ.contMDiff_apply 1
  have key := SkeinModule.mk_ofSet_eq_of_link_family (thickenedOrientation o) R A
    (Φ := fun u => (Φ u).map (Ψ 1) hΨ1 (hΨ.2.2.1 1 h1).1 (hΨ.2.2.1 1 h1).2.1)
    (fun i => hΨ1.comp (hΦ i))
    (fun u hu i t => hΨ.isInteriorPoint_one (hsub u hu (mem_iUnion.2 ⟨i, mem_range_self t⟩)))
    (a := -1) (b := 1) (by norm_num)
  rw [Knot.Link.carrier_map, Knot.Link.carrier_map] at key
  rw [curveClass_eq_mk_ofSet_image o R A (Φ 0) (hΨ.mono (hsub 0 h0)),
    curveClass_eq_mk_ofSet_image o R A (Φ 1) (hΨ.mono (hsub 1 h1))]
  exact key

/-- A set which meets the boundary of the surface and is not the union of the components of a
link has the class of the empty link, the unit of the skein algebra. -/
theorem curveClass_eq_one_of_not_link [T2Space F] {C : Set F} {x : F} (hx : x ∈ C)
    (hb : ¬ I.IsInteriorPoint x) (hC : ¬ ∃ (n : ℕ) (K : Knot.Link I F n), K.carrier = C) :
    curveClass o R A C = 1 := by
  have hS : ¬ ∃ (k : ℕ) (β : Fin k → ℝ × ℝ → F × ℝ), IsBandFamily (I.prod 𝓘(ℝ, ℝ)) β ∧
      C ×ˢ Icc (-1 : ℝ) 1 = bandSet β := by
    rintro ⟨k, β, hβ, hset⟩
    exact hb (isInteriorPoint_of_prod_Icc_eq_bandSet hβ hset hx)
  unfold curveClass FramedLink.ofSet
  rw [inwardCopy_of_not_link hC, dif_neg hS]
  rfl

end Class

end Skein
