import Canon.Lemmas.Skein.Bridge.RibbonRel
import Canon.Lemmas.Skein.HalfPlaneArc
import Canon.Lemmas.Skein.HalfPlaneMarkedSurface
import Canon.Lemmas.Skein.InteriorModule
import Canon.Lemmas.Skein.MarkedEmpty
import Canon.Lemmas.Skein.MarkedHalfPlane
import Canon.Lemmas.Skein.MullerShift
import Canon.Skein.MarkedSurfaceSkein

/-!
# The skein modules of a marked surface

Muller's skein module of a marked surface (`Skein.MullerSkein`) and that of Przytycki and Sikora
(`Skein.markedSurfaceSkeinModule`) are built from tangles with ends over the marked points.  The
framing at the ends is vertical in the first and parallel to the boundary in the second, and only in
the first does an arc vanish which bounds a disc with a segment over a marked point.

Without marked points there are no arcs.  Then both are the Kauffman bracket skein module of the
thickened surface.  With marked points they differ.

## Main results

* `SharedLemmasB.UnmarkedSkeins.exists_linearEquiv_mullerSkein`,
  `SharedLemmasB.UnmarkedSkeins.exists_linearEquiv_markedSurfaceSkeinModule`: the isomorphisms without
  marked points.
* `SharedLemmasB.UnmarkedSkeins.exists_forall_linearMap_ne`: a half-plane with two marked points.
-/

open scoped Manifold ContDiff
open Function Set Skein

noncomputable section

namespace SharedLemmasB.UnmarkedSkeins

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

omit [T2Space F] in
/-- Without marked points there is no trivial arc. -/
theorem not_isContractibleArcUnion (T T' : MarkedTangle (𝓡∂ 2) (∅ : Set F)) :
    ¬T.IsContractibleArcUnion T' := by
  rintro ⟨n, m, c, a, σ, j, D, -, -, -, -, htop, -⟩
  exact (htop 0 ⟨le_rfl, zero_le_one⟩).2

/-- **Without marked points Muller's skein module is the skein module of the thickened surface.**
There is a linear equivalence which sends the class of a framed link to the class of the tangle
with the same points. -/
theorem exists_linearEquiv_mullerSkein (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*)
    [CommRing R] (A : Rˣ) :
    ∃ e : SkeinModule (thickenedOrientation o) R A ≃ₗ[R] MullerSkein o (∅ : Set F) R A,
      ∀ (K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)) (T : MarkedTangle (𝓡∂ 2) (∅ : Set F)),
        T.1.1 = (K : Set (F × ℝ)) →
          e (SkeinModule.mk (thickenedOrientation o) R A K) = MullerSkein.mk o ∅ R A T := by
  let V := interiorSubset (𝓡∂ 2) F
  have : BoundarylessManifold (𝓡∂ 2) V := boundarylessManifold_interiorSubset
  have hE := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)
  have hV : ∀ x : F, (𝓡∂ 2).IsInteriorPoint x → x ∈ V := fun _ hx => hx
  have hPV : (∅ : Set F) ⊆ V := empty_subset _
  have hPb : (∅ : Set F) ⊆ (𝓡∂ 2).boundary F := empty_subset _
  have hcomp : ∀ x y : V, (x : F) ∈ (∅ : Set F) → (y : F) ∈ (∅ : Set F) →
      connectedComponentIn ((𝓡∂ 2).boundary V) x = connectedComponentIn ((𝓡∂ 2).boundary V) y →
        connectedComponentIn (∅ : Set F) (x : F) = connectedComponentIn (∅ : Set F) (y : F) :=
    fun _ _ hx => hx.elim
  -- the framed link of the interior with the points of a tangle
  choose U hU using fun T : MarkedTangle (𝓡∂ 2) (∅ : Set F) =>
    StatedTangle.exists_isPlusLift hV hPV hPb hcomp T
  choose K hK using fun T : MarkedTangle (𝓡∂ 2) (∅ : Set F) =>
    StatedTangle.exists_ofLink_eq ℤˣ (U T)
  have hKT : ∀ T : MarkedTangle (𝓡∂ 2) (∅ : Set F),
      T.1.1 = Prod.map (Subtype.val : V → F) (id : ℝ → ℝ) '' (K T : Set (V × ℝ)) := fun T =>
    (hU T).1.trans (congrArg (fun X => _ '' X.1.1) (hK T).symm)
  obtain ⟨G, hG⟩ := MullerSkein.exists_lift o (∅ : Set F) R A
    (fun T => SkeinModule.mk (thickenedOrientation (o.restrictOpens V)) R A (K T))
    (fun T T' h => by
      have h' := StatedTangle.IsPlusLift.isotopic hV hPV hPb hcomp h (hU T) (hU T')
      rw [← hK T, ← hK T'] at h'
      exact SkeinModule.mk_eq_of_isotopic _ R A (RibbonCurl.bandIsotopic_of_ofLink h').isotopic)
    (fun Tp T0 Ti h => by
      have h' := h.plusLift hV hPV hPb hcomp (hU Tp) (hU T0) (hU Ti)
      rw [← hK Tp, ← hK T0, ← hK Ti] at h'
      obtain ⟨Lp, L0, Li, hL, hp, h0, hi⟩ := h'.exists_isSkeinTriple_of_ofLink hE
      rw [← SkeinModule.mk_eq_of_isotopic _ R A hp, ← SkeinModule.mk_eq_of_isotopic _ R A h0,
        ← SkeinModule.mk_eq_of_isotopic _ R A hi]
      exact SkeinModule.mk_skeinTriple _ R A hL)
    (fun T T' h => by
      have h' := h.plusLift hV (hU T) (hU T')
      rw [← hK T, ← hK T'] at h'
      obtain ⟨φ, hφ, hd, hu, -⟩ := h'
      exact SkeinModule.mk_trivialUnion _ R A ⟨φ, hφ, hd, hu⟩)
    fun T T' h => (not_isContractibleArcUnion T T' h).elim
  -- the class of a framed link as a class of tangles
  obtain ⟨α, hα⟩ := exists_algHom_skeinModule_tangleSkein (∅ : Set F) Unit hE o R A
  let B : SkeinModule (thickenedOrientation o) R A →ₗ[R] MullerSkein o (∅ : Set F) R A :=
    Submodule.mapQ (TangleSkein.relSubmodule o ∅ Unit R A) (mullerSubmodule o ∅ R A) LinearMap.id
      (Submodule.span_mono subset_union_left) ∘ₗ α.toLinearMap
  have hB : ∀ (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)) (T : MarkedTangle (𝓡∂ 2) (∅ : Set F)),
      T.1.1 = (L : Set (F × ℝ)) →
        B (SkeinModule.mk (thickenedOrientation o) R A L) = MullerSkein.mk o ∅ R A T := by
    intro L T h
    obtain rfl : T = RibbonCurl.ofLink ∅ Unit L := StatedTangle.ext_of_fst_eq h
    exact congrArg _ (hα L)
  -- the framed links of the interior
  have hj := contMDiff_prodMap_id (contMDiff_subtype_val (U := V) (I := 𝓡∂ 2) (n := ∞))
  have hji : Injective (Prod.map (Subtype.val : V → F) (id : ℝ → ℝ)) := injective_prodMap_val
  have hjo := preserves_prodMap_id_of_contMDiff (contMDiff_subtype_val (U := V) (I := 𝓡∂ 2))
    (o.restrictOpens_preserves V)
  let C := SkeinModule.map (thickenedOrientation (o.restrictOpens V)) (thickenedOrientation o) R A
    (Prod.map (Subtype.val : V → F) (id : ℝ → ℝ))
  have hC : Bijective C := SkeinAlgebra.bijective_mapAlgHom_interiorSubset o R A
  have hBC : ∀ (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (V × ℝ)) (T : MarkedTangle (𝓡∂ 2) (∅ : Set F)),
      T.1.1 = Prod.map (Subtype.val : V → F) (id : ℝ → ℝ) '' (L : Set (V × ℝ)) →
        B (C (SkeinModule.mk _ R A L)) = MullerSkein.mk o ∅ R A T := fun L T h =>
    (congrArg B (SkeinModule.map_mk hj hji hjo L)).trans
      (hB _ T (h.trans (FramedLink.coe_map hj hji hjo L).symm))
  have hGBC : G ∘ₗ B ∘ₗ C = LinearMap.id := SkeinModule.hom_ext _ R A fun L => by
    let T := RibbonCurl.ofLink (∅ : Set F) Unit
      (L.map (Prod.map Subtype.val id) : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
    have hT : T.1.1 = Prod.map (Subtype.val : V → F) (id : ℝ → ℝ) '' (L : Set (V × ℝ)) :=
      FramedLink.coe_map hj hji hjo L
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hBC L T hT, hG, LinearMap.id_apply,
      FramedLink.ext (hji.image_injective ((hKT T).symm.trans hT))]
  refine ⟨LinearEquiv.ofBijective B ⟨fun x y h => ?_, LinearMap.range_eq_top.1 ?_⟩, hB⟩
  · obtain ⟨x, rfl⟩ := hC.2 x
    obtain ⟨y, rfl⟩ := hC.2 y
    exact congrArg C ((LinearMap.congr_fun hGBC x).symm.trans
      ((congrArg G h).trans (LinearMap.congr_fun hGBC y)))
  · rw [eq_top_iff, ← MullerSkein.span_range_mk o ∅ R A, Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    exact ⟨_, hBC (K T) T (hKT T)⟩

/-- Without marked points a tangle is a link: it has no component with end points. -/
theorem exists_markedLink_eq (T : MarkedTangle (𝓡∂ 2) (∅ : Set F)) :
    ∃ L : MarkedLink (𝓡∂ 2) (∅ : Set F), L.1 = T.1.1 := by
  obtain ⟨⟨B, e⟩, n, m, c, a, σ, hP, hB, -⟩ := T
  obtain rfl : m = 0 := by
    by_contra hm
    exact (hP.2.1 ⟨0, Nat.pos_of_ne_zero hm⟩ 0 (Or.inl rfl) 0 ⟨by norm_num, by norm_num⟩).1
  let K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
    ⟨B, n, c, hP.1.1, hB.trans (bandSystemSet_fin_zero_right c a)⟩
  exact ⟨K.toMarkedLink ∅, rfl⟩

/-- **Without marked points the skein module of Przytycki and Sikora is that of Muller.**  The
links of a surface without marked points and its tangles are the same sets of points, and there is
a linear equivalence which sends the class of a tangle to the class of the link with the same
points. -/
theorem exists_linearEquiv_markedSurfaceSkeinModule [SecondCountableTopology F]
    (M : MarkedSurface F (∅ : Set F)) (R : Type*) [CommRing R] (A : Rˣ) :
    (∀ T : MarkedTangle (𝓡∂ 2) (∅ : Set F), ∃ L : MarkedLink (𝓡∂ 2) (∅ : Set F), L.1 = T.1.1) ∧
    (∀ L : MarkedLink (𝓡∂ 2) (∅ : Set F), ∃ T : MarkedTangle (𝓡∂ 2) (∅ : Set F), T.1.1 = L.1) ∧
    ∃ e : MullerSkein M.orientation (∅ : Set F) R A ≃ₗ[R] markedSurfaceSkeinModule M R A,
      ∀ (T : MarkedTangle (𝓡∂ 2) (∅ : Set F)) (L : MarkedLink (𝓡∂ 2) (∅ : Set F)), T.1.1 = L.1 →
        e (MullerSkein.mk M.orientation ∅ R A T) = markedSurfaceSkeinModule.mk M R A L := by
  obtain ⟨e, he⟩ := exists_linearEquiv_mullerSkein M.orientation R A
  obtain ⟨e', he'⟩ : ∃ e' : markedSurfaceSkeinModule M R A ≃ₗ[R]
      SkeinModule (thickenedOrientation M.orientation) R A, ∀ L : MarkedLink (𝓡∂ 2) (∅ : Set F),
        e' (markedSurfaceSkeinModule.mk M R A L) = SkeinModule.mk _ R A L.toFramedLink := by
    obtain ⟨e', he', -⟩ := Skein.exists_linearEquiv_skeinModule M.orientation R A
    exact ⟨e', fun L => he' L _ L.coe_toFramedLink⟩
  refine ⟨exists_markedLink_eq, fun L => ⟨RibbonCurl.ofLink ∅ Unit L.toFramedLink,
    L.coe_toFramedLink⟩, e.symm.trans e'.symm, fun T L h => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, he', LinearEquiv.symm_apply_eq]
  exact (he _ T h).symm

attribute [local instance] Manifold.HalfPlane.t2Space Manifold.HalfPlane.secondCountableTopology

/-- The half-plane has finitely many marked points. -/
theorem finite_marks : MarkedHalfPlane.marks.Finite := by
  refine (toFinite ({HalfPlaneBand.pt 0 0, HalfPlaneBand.pt 0 1} : Set _)).subset ?_
  rintro x ⟨h0, h1⟩
  rw [← HalfPlaneArc.pt_val_self x, h0]
  rcases h1 with h1 | h1 <;> rw [h1] <;> simp

/-- **With marked points the two skein modules differ.**  In the half-plane with two marked points
the class of an arc from one of them to itself, which bounds a disc, is zero in the skein module of
Muller.  In that of Przytycki and Sikora, over a ground ring with `A + A⁻¹ = 1`, no link has the
class zero.  So no linear map from the first to the second sends classes of tangles to classes of
links.  The unit `3` of the field with seven elements is such an `A`. -/
theorem exists_forall_linearMap_ne (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    ∃ (P : Set (EuclideanHalfSpace 2)) (M : MarkedSurface (EuclideanHalfSpace 2) P)
      (T : MarkedTangle (𝓡∂ 2) P),
      ∀ (f : MullerSkein M.orientation P R A →ₗ[R] markedSurfaceSkeinModule M R A)
        (L : MarkedLink (𝓡∂ 2) P),
        f (MullerSkein.mk M.orientation P R A T) ≠ markedSurfaceSkeinModule.mk M R A L := by
  let M := HalfPlaneBand.halfPlaneMarkedSurface finite_marks MarkedHalfPlane.marks_subset_boundary
  obtain ⟨ε, hε⟩ : ∃ ε : markedSurfaceSkeinModule M R A →ₗ[R] R,
      ∀ L : MarkedLink (𝓡∂ 2) MarkedHalfPlane.marks, ε (markedSurfaceSkeinModule.mk M R A L) = 1 :=
    ⟨RelatorFunctional.lift _ _
      (linearCombination_one_of_mem_markedSkeinRelators M.orientation MarkedHalfPlane.marks hA),
      fun _ => (RelatorFunctional.lift_mk_single _ _ _).trans (mul_one 1)⟩
  refine ⟨MarkedHalfPlane.marks, M, MarkedHalfPlane.teardrop, fun f L h => ?_⟩
  have h0 : MullerSkein.mk M.orientation MarkedHalfPlane.marks R A MarkedHalfPlane.teardrop = 0 :=
    MullerSkein.mk_contractibleArc _ _ R A MarkedHalfPlane.exists_teardrop_disc
  have h1 := hε L
  rw [← h, h0, map_zero, map_zero] at h1
  exact zero_ne_one h1

end SharedLemmasB.UnmarkedSkeins
