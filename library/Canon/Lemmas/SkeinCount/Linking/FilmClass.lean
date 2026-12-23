/-
The films of a family of branes give homomorphisms on the homology of the points off γ.
-/
import Canon.Geometry.SkeinCount.Brane.LinkingForm
import Canon.Lemmas.Manifold.HypersurfaceFamily
import Canon.Lemmas.SkeinCount.Linking.Crossing
import Canon.Lemmas.SkeinCount.Linking.Unique

/-!
# The numbers of points on films as a homomorphism

The numbers of points of closed curves on the films `σ_s` of a family of branes are given by one
homomorphism on the first homology group of the points off `γ`.

## Main results

* `SkeinsOnBranes.BraneFamily.exists_map_loopClass`: the map of first homology groups of a map.
* `SkeinsOnBranes.BraneFamily.Film.exists_hom`: the homomorphism.
-/

open Module Set AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type} [TopologicalSpace N] [ChartedSpace HN N]

/-- A closed curve that moves to a smooth one is freely homotopic to it. -/
theorem isCurveOf_of_homotopy {c : C(Circle, N)} {h : unitInterval × ℝ → N} (hh : Continuous h)
    (hper : ∀ t θ, h (t, θ + 1) = h (t, θ)) (h0 : ∀ θ, c (unitExp θ) = h (0, θ))
    (h1 : ContMDiff 𝓘(ℝ, ℝ) IN ∞ fun θ => h (1, θ)) : IsCurveOf IN c fun θ => h (1, θ) := by
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) IN ∞ fun q : ℝ × ℝ => h (1, q.2) := h1.comp contDiff_snd.contMDiff
  have hc : Continuous (unitDescent fun θ => h (1, θ)) :=
    ((contMDiff_unitDescent hs fun _ => hper 1).comp
      (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id)).continuous
  have hu (θ : ℝ) : unitDescent (fun θ => h (1, θ)) (unitExp θ) = h (1, θ) :=
    congrFun (unitDescent_comp_unitExp (hper 1)) θ
  refine ⟨h1, hper 1, ⟨_, hc⟩, hu, FundamentalGroup.homotopic_of_square
    ⟨fun q => h (q.1, q.2), hh.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))⟩ (fun t => ?_) (fun t => h0 t) fun t => hu t⟩
  simpa using (hper t 0).symm

end Manifold

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  {B : BraneFamily σ IM M}

namespace BraneFamily

/-- A continuous map gives a homomorphism of first homology groups, which sends the class of a
closed curve to that of its image. -/
theorem exists_map_loopClass {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z)) :
    ∃ T : (singularChainComplexB ℤ Y).homology 1 →+ (singularChainComplexB ℤ Z).homology 1,
      ∀ c : C(Circle, Y), T (loopClass c) = loopClass (f.comp c) := by
  refine ⟨((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom).toAddMonoidHom, fun c => ?_⟩
  refine (congrArg _
    (cycleClass_loopChain (FundamentalGroup.representsLoop_circleClass c))).trans ?_
  refine (Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) f _ _).trans ?_
  exact (cycleClass_loopChain (FundamentalGroup.representsLoop_circleClass (f.comp c))).symm

namespace Film

variable (φ : B.Film)

/-- The multiplicities, sorted by the components, are locally constant. -/
theorem isLocallyConstant_single :
    IsLocallyConstant fun b : φ.carrier => Finsupp.single (φ.component b) (φ.weight b) :=
  φ.component.isLocallyConstant.prodMk φ.weight.isLocallyConstant |>.comp
    fun p : ConnectedComponents M × ℤ => Finsupp.single p.1 p.2

/-- The numbers of points of a closed curve on the parts of a film, as one sum with weights. -/
theorem curveNumber_eq_finsum (s : P) (c : ℝ → M) : φ.curveNumber s c =
    ∑ᶠ q ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set φ.carrier), Manifold.intersectionSign
      Manifold.lineOrientation φ.orientation B.orientation c (φ.toFun s) q.1 q.2 •
        Finsupp.single (φ.component q.2) (φ.weight q.2) :=
  finsum_congr fun q => finsum_congr fun _ => by
    rw [Finsupp.smul_single, smul_eq_mul, mul_comm]

/-- The films at all times form a proper map. -/
theorem isProperMap_family :
    IsProperMap fun q : φ.carrier × P => (φ.toFun q.2 q.1, q.2) :=
  ((Homeomorph.prodComm P M).isProperMap.comp φ.isProperMap_toFun).comp
    (Homeomorph.prodComm φ.carrier P).isProperMap

/-- The films at all times form a smooth map. -/
theorem contMDiff_family :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, P)) IM ∞ fun q : φ.carrier × P => φ.toFun q.2 q.1 :=
  φ.contMDiff_toFun.comp (contMDiff_snd.prodMk contMDiff_fst)

/-- The points of `L` off `γ`, with their times. -/
def offBoundary [T2Space M] : TopologicalSpace.Opens (M × P) :=
  ⟨((fun q : φ.carrier × P => (φ.toFun q.2 q.1, q.2)) '' ((𝓡∂ 2).boundary φ.carrier ×ˢ univ))ᶜ,
    (φ.isProperMap_family.isClosedMap _ (((𝓡∂ 2).isClosed_boundary one_ne_zero).prod
      isClosed_univ)).isOpen_compl⟩

/-- The boundary of the film consists of the places of `γ`. -/
theorem mem_offBoundary_iff [T2Space M] {m : M} {s : P} :
    (m, s) ∈ φ.offBoundary ↔ ∀ w, (w, m) ∉ B.crossing s := by
  obtain ⟨e, he⟩ := φ.exists_boundary_equiv s
  refine ⟨fun h w hw => h ?_, fun h => ?_⟩
  · refine ⟨(e.symm ⟨_, hw⟩, s), ⟨(e.symm ⟨_, hw⟩).2, trivial⟩, Prod.ext ?_ rfl⟩
    exact (he _).1.symm.trans (by rw [e.apply_symm_apply])
  · rintro ⟨⟨b, s'⟩, ⟨hb, -⟩, hm⟩
    obtain rfl : s' = s := congrArg Prod.snd hm
    have hm' : φ.toFun s' b = m := congrArg Prod.fst hm
    have h1 : ((e ⟨b, hb⟩).1.1, m) = (e ⟨b, hb⟩).1 :=
      Prod.ext rfl (hm'.symm.trans (he ⟨b, hb⟩).1.symm)
    exact h (e ⟨b, hb⟩).1.1 (h1 ▸ (e ⟨b, hb⟩).2)

/-- The points off `γ` as points of `L`. -/
theorem exists_lift [T2Space X] [T2Space M] : ∃ ℓ : C(B.offReturn, φ.offBoundary),
    ∀ q, B.map (ℓ q).1.2 (ℓ q).1.1 = q.1.1 ∧ (ℓ q).1.2 = q.1.2 := by
  let e := B.isClosedEmbedding_map.isEmbedding.toHomeomorph
  have hr (q : B.offReturn) : (q.1.2, q.1.1) ∈ range fun p : P × M => (p.1, B.map p.1 p.2) := by
    obtain ⟨m, hm, -⟩ := q.2
    exact ⟨(q.1.2, m), Prod.ext rfl hm⟩
  have he (q : B.offReturn) : ((e.symm ⟨_, hr q⟩).1, B.map (e.symm ⟨_, hr q⟩).1
      (e.symm ⟨_, hr q⟩).2) = (q.1.2, q.1.1) :=
    congrArg Subtype.val (e.apply_symm_apply ⟨_, hr q⟩)
  have hc : Continuous fun q : B.offReturn => e.symm ⟨_, hr q⟩ := e.symm.continuous.comp
    ((continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk hr)
  have hm (q : B.offReturn) :
      ((e.symm ⟨_, hr q⟩).2, (e.symm ⟨_, hr q⟩).1) ∈ φ.offBoundary := by
    refine φ.mem_offBoundary_iff.2 fun w hw => ?_
    obtain ⟨m, -, -, h⟩ := q.2
    have h1 := B.chainMap_eq_of_mem_crossing hw
    have h2 : (e.symm ⟨_, hr q⟩).1 = q.1.2 := congrArg Prod.fst (he q)
    refine hw.1 (h w ?_)
    rw [← h2]
    exact h1.trans (congrArg Prod.snd (he q))
  exact ⟨⟨fun q => ⟨_, hm q⟩, (hc.snd.prodMk hc.fst).subtype_mk hm⟩, fun q =>
    ⟨congrArg Prod.snd (he q), congrArg Prod.fst (he q)⟩⟩

/-- **The numbers of points on the films are a homomorphism** on the first homology group of the
points off `γ`. -/
theorem exists_hom [T2Space X] [T2Space M] [IM.Boundaryless] [FiniteDimensional ℝ P] :
    ∃ K : (singularChainComplexB ℤ B.offReturn).homology 1 →+ (ConnectedComponents M →₀ ℤ),
      ∀ (c : C(Circle, B.offReturn)) (s : P) (h : ℝ × ℝ → M), ContMDiff 𝓘(ℝ, ℝ × ℝ) IM ∞ h →
      (∀ t θ, h (t, θ + 1) = h (t, θ)) →
      (∀ θ, (c (Circle.exp (2 * Real.pi * θ)) : X × P) = (B.map s (h (0, θ)), s)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ θ w, (w, h (t, θ)) ∉ B.crossing s) →
      Manifold.Transverse 𝓘(ℝ, ℝ) (𝓡∂ 2) IM (fun θ => h (1, θ)) (φ.toFun s) →
      K (loopClass c) = φ.curveNumber s fun θ => h (1, θ) := by
  obtain ⟨K, hK⟩ := Manifold.exists_hom_of_family (N := φ.offBoundary) φ.orientation B.orientation
    (by rw [B.finrank_eq_three]) φ.contMDiff_family φ.isProperMap_family
    φ.isLocallyConstant_single fun b hb s h => h ⟨(b, s), ⟨hb, trivial⟩, rfl⟩
  obtain ⟨ℓ, hℓ⟩ := φ.exists_lift
  obtain ⟨T, hT⟩ := exists_map_loopClass ℓ
  refine ⟨K.comp T, fun c s h hh hper h0 hγ ht => ?_⟩
  have hmem (t : unitInterval) (θ : ℝ) : (h (t, θ), s) ∈ φ.offBoundary :=
    φ.mem_offBoundary_iff.2 (hγ t t.2 θ)
  let h' : unitInterval × ℝ → φ.offBoundary := fun q => ⟨(h (q.1, q.2), s), hmem q.1 q.2⟩
  have hc : Manifold.IsCurveOf (IM.prod 𝓘(ℝ, P)) (ℓ.comp c) fun θ => h' (1, θ) := by
    refine Manifold.isCurveOf_of_homotopy (((hh.continuous.comp ((continuous_subtype_val.comp
      continuous_fst).prodMk continuous_snd)).prodMk continuous_const).subtype_mk _)
      (fun t θ => Subtype.ext (Prod.ext (hper t θ) rfl)) (fun θ => Subtype.ext ?_)
      (Manifold.contMDiff_opens_iff.2 ((hh.comp
        (contMDiff_const.prodMk_space contMDiff_id)).prodMk contMDiff_const))
    obtain ⟨h1, h2⟩ := hℓ (c (Manifold.unitExp θ))
    have h3 : (c (Manifold.unitExp θ) : X × P) = (B.map s (h (0, θ)), s) := h0 θ
    rw [h3] at h1 h2
    rw [h2] at h1
    exact Prod.ext (B.injective_map s h1) h2
  refine (congrArg K (hT c)).trans ((hK _ s _ (hmem 1) hc ht).trans ?_)
  exact (φ.curveNumber_eq_finsum s _).symm

end Film

end BraneFamily

end SkeinsOnBranes
