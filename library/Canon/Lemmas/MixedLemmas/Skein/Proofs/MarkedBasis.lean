/-
The multicurve basis of the skein module of framed links of a marked surface.
-/
import Canon.Lemmas.SurfaceDiagram.Bracket
import Canon.Lemmas.MixedLemmas.Skein.DrawnMulticurve
import Canon.Lemmas.MixedLemmas.Skein.DrawnSlide
import Canon.Lemmas.MixedLemmas.Skein.EndChartsExist
import Canon.Lemmas.MixedLemmas.Skein.LevelFraming
import Canon.Lemmas.MixedLemmas.Skein.LevelPush
import Canon.Lemmas.MixedLemmas.Skein.MovedClass
import Canon.Lemmas.MixedLemmas.Skein.Proofs.MarkedSpan
import Canon.Lemmas.MixedLemmas.Skein.RelMulticurve
import Canon.Lemmas.MixedLemmas.Skein.SkeinClass
import Canon.Lemmas.MixedLemmas.Skein.StraightMulticurve
import Canon.Skein.MarkedSurface

/-!
# The multicurve basis of the skein module of framed links

Let `(F, B)` be a marked surface.  Every multicurve of `(F, B)` which is the diagram of a link has a
skein class in the skein module of framed links, isotopic multicurves have the same one, and these
skein classes form a basis.  If the boundary components with marked points are circles, every
multicurve is the diagram of a link.

The ends of the links are made standard in charts about the marked points.  For every list of the
marked points the relative skein module of links with these standard ends is isomorphic to the one
of links with ends on the middle level, after the marked points, and the latter maps to the module
of link diagrams.  The framed links which are flat on the middle level span, and they go to unit
multiples of the classes of their core curves, so the skein classes of the multicurves are
independent.

## Main results

* `FurtherNotions.MarkedLinks.exists_isDrawnBy`: when every multicurve is the diagram of a link.
* `MixedLemmas.Skein.exists_basis_markedSkeinModule`: the basis.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein _root_.Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {r k : ℕ} {o : Manifold.Orientation (𝓡∂ 2) F}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {R : Type*} [CommRing R] {A : Rˣ}
  [T2Space F]

/-- **The link drawn by a flat framing.**  Curves which, laid on the middle level, are the core of a
flat system of bands draw the link to which the bands go under a map along the fibres of the level
push. -/
theorem IsEndCharts.exists_isDrawnBy (hκ : IsEndCharts o B κ) {φ : ℝ → F → F} {η : F → ℝ}
    (hφ : IsForwardFlow o B φ) (hη : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η) {ξ : Fin k → ℝ → F × ℝ}
    (hξ : ∀ e, IsMarkedEnd B κ (ξ e)) (hξB : ∀ e, (ξ e 0).1 ∈ B) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    {g : F × unitInterval → F × ℝ}
    (hg : IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ (fun i p => g (b i p)) fun j p => g (a j p))
    (hgφ : ∀ q ∈ bandSet b ∪ arcSet a, push φ (g q) = q.1 ∧
      (q.2 = unitInterval.half → (g q).2 = η q.1))
    (hflat : bandSet b ∪ arcSet a ⊆ univ ×ˢ {unitInterval.half}) {C : Set F}
    (hC : relCoreSet b a = (fun x => (x, unitInterval.half)) '' C) :
    ∃ L : MarkedLink (𝓡∂ 2) B, L.1 = g '' (bandSet b ∪ arcSet a) ∧ IsFlatlyDrawnBy o L C := by
  have hL : g '' (bandSet b ∪ arcSet a) =
      bandSystemSet (fun i p => g (b i p)) fun j p => g (a j p) := by
    rw [bandSystemSet_eq_bandSet_union_arcSet, image_union, bandSet_comp, arcSet_map]
  have hp := isMarkedLinkParam_of_isMarkedEnd hκ hξ hg
  refine ⟨⟨_, n, m, _, _, hp, hL⟩, rfl, φ, η, n, m, _, _, hφ, hη, hp, hL, fun j => ?_, ?_, ?_⟩
  · obtain ⟨i, i', h⟩ := hg.2.2.2.2.2.2.2.1 j
    obtain ⟨h0, h1⟩ := h 0 (by simp)
    rw [neg_zero] at h0
    exact ⟨(congrArg Prod.fst h0).symm ▸ hξB _, (congrArg Prod.fst h1).symm ▸ hξB _⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [(hgφ q hq).1]
    exact (hgφ q hq).2 (hflat hq).2
  · have hcore : relCoreSet (fun i p => g (b i p)) (fun j p => g (a j p)) = g '' relCoreSet b a :=
      relCoreSet_comp g b a
    rw [hcore, image_image, image_congr fun q hq => (hgφ q (relCoreSet_subset b a hq)).1, hC,
      image_image, image_id']

/-- **Flat multicurves draw links.**  For every list `β` of charts the relative skein modules of the
framed points over the marked points and of those after the marked points are isomorphic, and each
smooth relative multicurve with its ends at the centres of the latter draws a link with ends over
the marked points, whose class goes to that of a framing of the multicurve. -/
theorem IsEndCharts.exists_linearEquiv_isDrawnBy (hκ : IsEndCharts o B κ) (R : Type*) [CommRing R]
    (A : Rˣ) (β : Fin k → Fin r) :
    ∃ e : Directed.RelSkeinModule (thickenedOrientation o) univ (fibreEnds κ β) R A ≃ₗ[R]
        Directed.RelSkeinModule (o.prod (Manifold.Orientation.icc 0 1)) univ (levelEnds κ β) R A,
      ∀ C : Set F, Surface.IsSmoothRelMulticurve (levelPoints κ β) C →
        ∃ (L : MarkedLink (𝓡∂ 2) B) (K : Set (F × unitInterval)), IsFlatlyDrawnBy o L C ∧
          Directed.IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (fibreEnds κ β) L.1 ∧
          Directed.IsRelFramingOf ((𝓡∂ 2).prod (𝓡∂ 1)) univ (levelEnds κ β) K
            ((fun x => (x, unitInterval.half)) '' C) ∧
          e (Directed.RelSkeinModule.mk _ univ _ R A L.1) =
            Directed.RelSkeinModule.mk _ univ _ R A K := by
  obtain ⟨φ, η, hφ, hη, h⟩ := hκ.exists_linearEquiv_levelEnds k
  obtain ⟨e, he⟩ := h β R A
  refine ⟨e, fun C hC => ?_⟩
  obtain ⟨K, hK, hflat⟩ := exists_flat_isRelFramingOf hκ hC
  obtain ⟨-, n, m, b, a, hba, rfl, hcore⟩ := id hK
  obtain ⟨g, hg, hge, hgq⟩ := he n m b a hba
  obtain ⟨L, hL, hLC⟩ := hκ.exists_isDrawnBy hφ hη (fun e => isMarkedEnd_endArc hκ
    (fun e => (e : ℝ) + 1) (θ := fun _ t => t) (e := e) isSubArcParam_id ⟨0, by norm_num, rfl⟩)
    (fun e => hκ.range_eq ▸ mem_range_self (β e)) hg hgq hflat hcore.symm
  refine ⟨L, _, hLC, ⟨n, m, _, _, hg, ?_⟩, hK, by rw [hL, hge]⟩
  rw [hL, image_union, bandSet_comp, arcSet_map]

/-- **Multicurves with standard ends.**  A multicurve with its ends at the centres of the framed
points after the marked points is a smooth relative multicurve. -/
theorem _root_.FurtherNotions.MarkedLinks.isSmoothRelMulticurve_of_levelPoints {β : Fin k → Fin r}
    {D : SurfaceDiagram B} (hD : D.IsMulticurve)
    (hP : D.carrier ∩ (𝓡∂ 2).boundary F = levelPoints κ β) :
    Surface.IsSmoothRelMulticurve (levelPoints κ β) D.carrier :=
  hP ▸ isSmoothRelMulticurve_of_isMulticurveOf
    ⟨hD.1, fun p hp h => hD.2 p hp h.isContractibleCurve⟩

variable [SecondCountableTopology F]

/-- **Multicurves draw links.**  If the boundary components with marked points are compact, every
class of multicurves contains the diagram of a link. -/
theorem _root_.FurtherNotions.MarkedLinks.exists_isDrawnBy (S : MarkedSurface F B)
    (hc : ∀ x ∈ B, IsCompact (connectedComponentIn ((𝓡∂ 2).boundary F) x))
    (c : MulticurveClass B) : ∃ D ∈ c, ∃ L, IsDrawnBy S.orientation L D := by
  obtain ⟨r, κ, hκ⟩ := exists_isEndCharts S.orientation S.finite S.subset_boundary
  obtain ⟨D, hD, rfl⟩ := MulticurveClass.exists_of_eq c
  obtain ⟨k, β, -, D', hDD', -, hP⟩ := hκ.exists_isotopicB_levelPoints hc hD.1
  have hD' := hD.of_isotopic hDD'
  obtain ⟨L, hL⟩ := hκ.exists_isFlatlyDrawnBy
    (FurtherNotions.MarkedLinks.isSmoothRelMulticurve_of_levelPoints hD' hP)
  exact ⟨D', ⟨hD', hDD'⟩, L, hL.isDrawnBy⟩

/-- **The multicurve basis of the skein module of framed links.**  The classes of the multicurves
which are diagrams of links form a basis of the skein module of framed links of the marked surface,
each standing for the skein class of its multicurves. -/
theorem exists_basis_markedSkeinModule (S : MarkedSurface F B) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ b : Module.Basis {c : MulticurveClass B // ∃ D ∈ c, ∃ L, IsDrawnBy S.orientation L D} R
        (MarkedSkeinModule S.orientation B R A),
      ∀ c, ∀ D ∈ c.1, ∀ v, IsSkeinClassOf v D.carrier ↔ v = b c := by
  obtain ⟨r, κ, hκ⟩ := exists_isEndCharts S.orientation S.finite S.subset_boundary
  choose e he using fun k (β : Fin k → Fin r) => hκ.exists_linearEquiv_isDrawnBy R A β
  choose j hj using fun k (β : Fin k → Fin r) => exists_linearMap_fibreEnds hκ β R A
  choose T hT using fun k (β : Fin k → Fin r) =>
    hκ.exists_linearMap_levelEnds β (S.orientation.prod (Manifold.Orientation.icc 0 1)) R A
  have := Manifold.locallyCompact_of_finiteDimensional (M := F) (𝓡∂ 2)
  obtain ⟨g, hg⟩ := exists_linearMap_of_fibreEnds hκ fun k β => T k β ∘ₗ (e k β).toLinearMap
  let I := {c : MulticurveClass B // ∃ D ∈ c, ∃ L, IsDrawnBy S.orientation L D}
  -- the skein class of a class of multicurves, and its image in the module of link diagrams
  have key : ∀ c : I, ∃ v, ∃ D ∈ c.1, IsSkeinClassOf v D.carrier ∧
      ∃ u : Rˣ, g v = u • DiagramSkeinModule.mk R A D := by
    rintro ⟨c, D, hDc, L₀, hL₀⟩
    obtain ⟨hD, rfl⟩ := MulticurveClass.exists_of_eq_of_mem hDc
    obtain ⟨k, β, hβ, D', hDD', -, hP⟩ :=
      FurtherNotions.MarkedLinks.exists_isotopicB_levelPoints hκ hL₀ hD.1
    have hD'm := hD.of_isotopic hDD'
    have hD' := FurtherNotions.MarkedLinks.isSmoothRelMulticurve_of_levelPoints hD'm hP
    obtain ⟨L, K, hL, hLr, hK, heL⟩ := he k β _ hD'
    obtain ⟨u, hu⟩ := hT k β D' K hD'm.1 hD' hK
    refine ⟨_, D', ⟨hD'm, hDD'⟩, ⟨D', L, rfl, hD'm, hL.isDrawnBy, rfl⟩, u, ?_⟩
    rw [hg _ _ hβ _ hLr, LinearMap.comp_apply, LinearEquiv.coe_coe, heL, hu]
  choose v D hDc hvD u hu using key
  have hv : ∀ c : I, ∀ D' ∈ c.1, ∀ x, IsSkeinClassOf x D'.carrier ↔ x = v c := fun c D' hD' x => by
    obtain ⟨h1, h1c⟩ := MulticurveClass.exists_of_eq_of_mem (hDc c)
    obtain ⟨h2, h2c⟩ := MulticurveClass.exists_of_eq_of_mem hD'
    have h := (MulticurveClass.of_eq_of_iff h1 h2).1 (h1c.trans h2c.symm)
    exact ⟨fun hx => (hx.isotopicB h.symm).unique S.finite (hvD c),
      fun hx => hx ▸ (hvD c).isotopicB h⟩
  -- independence, in the module of link diagrams
  have hli : LinearIndependent R v := by
    refine LinearIndependent.of_comp g ?_
    have hs : ∀ c : MulticurveClass B, ∃ D' ∈ c, ∀ h, D' = D ⟨c, h⟩ := fun c => by
      by_cases h : ∃ D ∈ c, ∃ L, IsDrawnBy S.orientation L D
      · exact ⟨_, hDc ⟨c, h⟩, fun _ => rfl⟩
      · obtain ⟨D', hD', rfl⟩ := MulticurveClass.exists_of_eq c
        exact ⟨D', ⟨hD', SurfaceDiagram.IsotopicB.refl _⟩, fun h' => (h h').elim⟩
    choose s hsc hs using hs
    have h := ((DiagramSkeinModule.linearIndependent_mk R A S.subset_boundary s hsc).comp
      (Subtype.val : I → _) Subtype.val_injective).units_smul u
    have h1 : g ∘ v = u • ((fun c => DiagramSkeinModule.mk R A (s c)) ∘ Subtype.val) :=
      funext fun c => (hu c).trans (congrArg (u c • DiagramSkeinModule.mk R A ·) (hs c.1 c.2).symm)
    exact h1 ▸ h
  -- spanning, by flat framings
  have hsp : ⊤ ≤ Submodule.span R (range v) := by
    rw [← MarkedSkeinModule.span_range_mk, Submodule.span_le]
    rintro _ ⟨L', rfl⟩
    obtain ⟨k, β, -, x, hx⟩ := exists_linearMap_fibreEnds_eq hκ R A L'
    have key : ∀ C, Surface.IsSmoothRelMulticurve (levelPoints κ β) C →
        ∃ K : Set (F × unitInterval),
          Directed.IsRelFramingOf ((𝓡∂ 2).prod (𝓡∂ 1)) univ (levelEnds κ β) K
          ((fun x => (x, unitInterval.half)) '' C) ∧
          ∃ y, e k β y = Directed.RelSkeinModule.mk _ univ _ R A K ∧
          j k β y ∈ range v := fun C hC => by
      obtain ⟨D₀, rfl, h0⟩ := SurfaceDiagram.exists_carrier_eq_of_isSmoothRelMulticurve hC
      have hD := isMulticurve_of_isSmoothRelMulticurve S.orientation
        (D := (hκ.spanEnds β).diagram D₀) h0 hC
      obtain ⟨L, K, hL, hLr, hK, heL⟩ := he k β _ hC
      have hD' : (hκ.spanEnds β).diagram D₀ ∈ MulticurveClass.of _ hD :=
        ⟨hD, SurfaceDiagram.IsotopicB.refl _⟩
      refine ⟨K, hK, _, heL, ⟨MulticurveClass.of _ hD, _, hD', L, hL.isDrawnBy⟩, ?_⟩
      rw [hj k β _ hLr, linkClass_eq]
      exact ((hv _ _ hD' _).1 ⟨_, L, rfl, hD, IsFlatlyDrawnBy.isDrawnBy hL, rfl⟩).symm
    choose! K hK y hy hyv using key
    have h1 := Submodule.mem_map_of_mem (f := j k β ∘ₗ (e k β).symm.toLinearMap)
      ((hκ.span_levelEnds_eq_top β _ R A hK).ge (Submodule.mem_top (x := e k β x)))
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hx _ (hj k β),
      Submodule.map_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hy C hC, LinearEquiv.symm_apply_apply]
    exact hyv C hC
  refine ⟨Module.Basis.mk hli hsp, fun c D' hD' x => ?_⟩
  rw [Module.Basis.mk_apply]
  exact hv c D' hD' x

end MixedLemmas.Skein
