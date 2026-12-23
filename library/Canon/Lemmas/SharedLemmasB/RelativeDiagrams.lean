/-
The relative skein module of an interval bundle inside the skein module of link diagrams.
-/
import Canon.Lemmas.Checks.SurfaceCurves.TrivialCurves
import Canon.Lemmas.Skein.RelFibred.BasisOf
import Canon.Lemmas.Skein.RelFibred.DiagramMap
import Canon.Lemmas.Skein.RelFibred.Span.Framings
import Canon.Lemmas.Skein.Relative.StandardPosition

/-!
# Relative links and link diagrams with ends

Let `W` be an interval bundle over a surface `F`, with framed points whose centres lie on the
middle level over a set `P` of boundary points of `F`.  The relative skein module
(`Skein.Directed.RelSkeinModule`) is spanned by the framed links of `W` with an end at every framed
point, the skein module of diagrams (`Skein.DiagramSkeinModule`) by the link diagrams of `F`, here
with ends in `P`.  The first is the part of the second spanned by the diagrams of relative links.
-/

open scoped Manifold ContDiff
open Set

namespace SharedLemmasB.RelativeDiagrams

open Skein Skein.RelFibred Skein.SurfaceDiagram Surface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The closed curves which bound a smooth disc are contractible, so the module in which they are
removed maps to the skein module of diagrams. -/
noncomputable def forget (R : Type*) [CommRing R] (A : Rˣ) (B : Set F) :
    LoopSkein BoundsSmoothDisk R A B →ₗ[R] DiagramSkeinModule R A B :=
  Submodule.mapQ _ _ LinearMap.id <| Submodule.span_mono <| union_subset_union_right _ <| by
    rintro x ⟨D, D', ⟨q, hq, hT, h⟩, rfl⟩
    exact ⟨D, D', ⟨q, hq, hT.isContractibleCurve, h⟩, rfl⟩

/-- A diagram without crossings on a smooth relative multicurve is a multicurve. -/
theorem isMulticurve_of_isSmoothRelMulticurve {P B : Set F} {D : SurfaceDiagram B}
    (h0 : D.crossings = ∅) (hD : IsSmoothRelMulticurve P D.carrier) : D.IsMulticurve := by
  refine ⟨h0, fun q hq h => ?_⟩
  rcases (hD.connectedComponentIn hq).2 with h1 | ⟨γ, hγ, -, hinj, -, -, hC⟩
  · exact h1.2 ((Checks.boundsSmoothDisk_iff_isContractibleCurve h1.1).2 h)
  · obtain ⟨δ, hδ, hr, -⟩ := h
    have hγe := ((continuousOn_iff_continuous_domRestrict.1 hγ.continuousOn).isClosedEmbedding
      (injOn_iff_injective.1 hinj)).isEmbedding
    have hmem : ∀ z, ∃ t : Icc (0 : ℝ) 1, γ t = δ z := fun z => by
      obtain ⟨t, ht, h⟩ := (hr.trans hC).subset (mem_range_self z)
      exact ⟨⟨t, ht⟩, h⟩
    choose τ hτ using hmem
    have hc : Continuous τ := hγe.continuous_iff.2 (by
      rw [show (Icc (0 : ℝ) 1).domRestrict γ ∘ τ = δ from funext hτ]
      exact δ.continuous)
    refine Circle.not_injective_of_continuous_real (continuous_subtype_val.comp hc)
      fun z w hzw => ?_
    rw [← hδ.injective.eq_iff, ← hτ, ← hτ, Subtype.ext hzw]

/-- The classes of the smooth relative multicurves are linearly independent in the skein module of
diagrams. -/
theorem exists_linearIndependent (P : Set F) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ v : SmoothRelMulticurveClass P → DiagramSkeinModule R A ((𝓡∂ 2).boundary F \ P),
      LinearIndependent R v ∧ ∀ (D : SurfaceDiagram ((𝓡∂ 2).boundary F \ P))
        (hC : IsSmoothRelMulticurve P D.carrier), D.crossings = ∅ →
        v (SmoothRelMulticurveClass.mk D.carrier hC) = DiagramSkeinModule.mk R A D := by
  obtain ⟨b, hb⟩ := exists_basis_multicurveClass (B := (𝓡∂ 2).boundary F \ P) R A sdiff_subset
  have key : ∀ c : SmoothRelMulticurveClass P, ∃ D : SurfaceDiagram ((𝓡∂ 2).boundary F \ P),
      ∃ hC : IsSmoothRelMulticurve P D.carrier, D.crossings = ∅ ∧
        SmoothRelMulticurveClass.mk D.carrier hC = c := fun c => by
    obtain ⟨C, hC, rfl⟩ := c.exists_mk_eq
    obtain ⟨D, rfl, h0⟩ := exists_carrier_eq_of_isSmoothRelMulticurve hC
    exact ⟨D, hC, h0, rfl⟩
  choose D hD h0 hcls using key
  have hm : ∀ c, (D c).IsMulticurve := fun c => isMulticurve_of_isSmoothRelMulticurve (h0 c) (hD c)
  refine ⟨fun c => b (MulticurveClass.of (D c) (hm c)), b.linearIndependent.comp _ fun c c' h => ?_,
    fun D' hC hD0 => ?_⟩
  · have hiso := (MulticurveClass.of_eq_of_iff (hm c) (hm c')).1 h
    rw [isotopicB_iff_smoothIsotopicRelBoundary (hD c).even_ncard.1 (h0 c) (h0 c')] at hiso
    rw [← hcls c, ← hcls c']
    exact (SmoothRelMulticurveClass.mk_eq_mk_iff _ _).2 hiso
  · rw [← hb D' (isMulticurve_of_isSmoothRelMulticurve hD0 hC)]
    refine congrArg b ((MulticurveClass.of_eq_of_iff _ _).2 ?_)
    rw [isotopicB_iff_smoothIsotopicRelBoundary hC.even_ncard.1 (h0 _) hD0]
    exact (SmoothRelMulticurveClass.mk_eq_mk_iff (hD _) hC).1 (hcls _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- The case of framed points in standard position. -/
theorem exists_injective_of_isStandardEnds (hI : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I W) (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hξ : IsFramedPoints I univ ξ) {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (hst : IsStandardEnds s ξ χ)
    (hcol : ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source) {P : Set F}
    (hP : {x : F | ∃ i, s x = ξ i 0} = P) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ Φ : Directed.RelSkeinModule o univ ξ R A →ₗ[R] DiagramSkeinModule R A ((𝓡∂ 2).boundary F \ P),
      Function.Injective Φ ∧
      (∀ (D : SurfaceDiagram ((𝓡∂ 2).boundary F \ P)) (L : Set W),
        IsSmoothRelMulticurve P D.carrier → D.crossings = ∅ →
        Directed.IsRelFramingOf I univ ξ L (s '' D.carrier) → ∃ m : ℤ,
          Φ (Directed.RelSkeinModule.mk o univ ξ R A L) =
            (((-(A ^ 3)) ^ m : Rˣ) : R) • DiagramSkeinModule.mk R A D) ∧
      LinearMap.range Φ ≤ Submodule.span R {y | ∃ D : SurfaceDiagram ((𝓡∂ 2).boundary F \ P),
        IsSmoothRelMulticurve P D.carrier ∧ D.crossings = ∅ ∧ y = DiagramSkeinModule.mk R A D} := by
  subst hP
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_relShadow hI hps hξ hst hcol o R A
  obtain ⟨Q, hQ, hU, hspan⟩ := exists_framings_span_eq_top hI o hps R A hξ hst hcol
  have hval : ∀ (D : SurfaceDiagram ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0})) (L : Set W),
      IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} D.carrier → D.crossings = ∅ →
      Directed.IsRelFramingOf I univ ξ L (s '' D.carrier) → ∃ m : ℤ,
        (forget R A _ ∘ₗ Φ) (Directed.RelSkeinModule.mk o univ ξ R A L) =
          (((-(A ^ 3)) ^ m : Rˣ) : R) • DiagramSkeinModule.mk R A D := fun D L hD h0 hL => by
    obtain ⟨m, hm⟩ := hΦ _ L hD hL D rfl h0
    refine ⟨m, ?_⟩
    rw [LinearMap.comp_apply, hm, map_smul]
    rfl
  refine ⟨forget R A _ ∘ₗ Φ, ?_, hval, ?_⟩
  · -- the classes of framings of the multicurves are a basis, with independent images
    obtain ⟨v, hv, hvD⟩ := exists_linearIndependent {x : F | ∃ i, s x = ξ i 0} R A
    have hex : ∀ c : {c : SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0} //
        ∃ C ∈ c, ∃ L, Directed.IsRelFramingOf I univ ξ L (s '' C)},
        ∃ L, ∃ C ∈ c.1, Directed.IsRelFramingOf I univ ξ L (s '' C) := fun c => by
      obtain ⟨C, hC, L, hL⟩ := c.2
      exact ⟨L, C, hC, hL⟩
    choose L hL using hex
    obtain ⟨hli, hsp⟩ := linearIndependent_and_span_of_linearMap Φ hΦ hQ hU hspan Subtype.val L
      Subtype.val_injective hL fun C L' hC hL' =>
        ⟨⟨SmoothRelMulticurveClass.mk C hC, C, ⟨hC, rfl⟩, L', hL'⟩, hC, rfl⟩
    have hu : ∀ c, ∃ u : Rˣ, (forget R A _ ∘ₗ Φ) (Directed.RelSkeinModule.mk o univ ξ R A (L c)) =
        u • (v ∘ Subtype.val) c := fun c => by
      obtain ⟨C, ⟨hC, hc⟩, hfr⟩ := hL c
      obtain ⟨D, rfl, h0⟩ := exists_carrier_eq_of_isSmoothRelMulticurve hC
      obtain ⟨m, hm⟩ := hval D (L c) hC h0 hfr
      exact ⟨(-(A ^ 3)) ^ m, by rw [hm, Function.comp_apply, ← hc, hvD D hC h0, Units.smul_def]⟩
    choose u hu using hu
    let b := Module.Basis.mk hli hsp.ge
    have hb : (forget R A _ ∘ₗ Φ) ∘ b = u • (v ∘ Subtype.val) := funext fun c => by
      rw [Function.comp_apply, Module.Basis.mk_apply, hu, Pi.smul_apply']
    have hind : LinearIndependent R ((forget R A _ ∘ₗ Φ) ∘ b) :=
      hb ▸ (hv.comp _ Subtype.val_injective).units_smul u
    refine fun x y hxy => b.repr.injective (hind ?_)
    rwa [← Finsupp.apply_linearCombination, ← Finsupp.apply_linearCombination,
      b.linearCombination_repr, b.linearCombination_repr]
  · rw [LinearMap.range_eq_map, ← hspan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨C, L, hq, rfl⟩, rfl⟩
    obtain ⟨hC, hL⟩ := hQ C L hq
    obtain ⟨D, rfl, h0⟩ := exists_carrier_eq_of_isSmoothRelMulticurve hC
    obtain ⟨m, hm⟩ := hval D L hC h0 hL
    rw [SetLike.mem_coe, hm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hC, h0, rfl⟩)

/-- **The relative skein module is a part of the skein module of diagrams.**  Let `W` be an
interval bundle over the surface `F`, with framed points whose centres lie on the middle level over
the boundary of `F`, and let `P` be the set of points of `F` under the centres.  There is an
injective linear map from the relative skein module of `W` to the skein module of the diagrams of
`F` with ends in `P` which sends a framing of a multicurve of the middle level to a power of `-A³`
times the class of this multicurve.  If every class of multicurves through `P` has a framing, the
image is spanned by these multicurves. -/
theorem exists_injective_relSkeinModule (hI : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I W) (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hξ : IsFramedPoints I univ ξ) (hc : ∀ i, ξ i 0 ∈ s '' (𝓡∂ 2).boundary F) {P : Set F}
    (hP : {x : F | ∃ i, s x = ξ i 0} = P) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ Φ : Directed.RelSkeinModule o univ ξ R A →ₗ[R] DiagramSkeinModule R A ((𝓡∂ 2).boundary F \ P),
      Function.Injective Φ ∧
      (∀ (D : SurfaceDiagram ((𝓡∂ 2).boundary F \ P)) (L : Set W),
        IsSmoothRelMulticurve P D.carrier → D.crossings = ∅ →
        Directed.IsRelFramingOf I univ ξ L (s '' D.carrier) → ∃ m : ℤ,
          Φ (Directed.RelSkeinModule.mk o univ ξ R A L) =
            (((-(A ^ 3)) ^ m : Rˣ) : R) • DiagramSkeinModule.mk R A D) ∧
      ((∀ c : SmoothRelMulticurveClass P,
        ∃ C ∈ c, ∃ L, Directed.IsRelFramingOf I univ ξ L (s '' C)) →
        LinearMap.range Φ = Submodule.span R {y | ∃ D : SurfaceDiagram ((𝓡∂ 2).boundary F \ P),
          IsSmoothRelMulticurve P D.carrier ∧ D.crossings = ∅ ∧
            y = DiagramSkeinModule.mk R A D}) := by
  obtain ⟨ξ', χ, hξ', hst, hcen, ⟨e, he⟩, hcol⟩ :=
    exists_linearEquiv_isStandardEnds_centres hI o hps R A hξ hc
  have hP' : {x : F | ∃ i, s x = ξ' i 0} = P := by simp only [← hP, hcen]
  obtain ⟨Φ, hinj, hval, hr⟩ := exists_injective_of_isStandardEnds hI o hps hξ' hst hcol hP' R A
  have hval' : ∀ (D : SurfaceDiagram ((𝓡∂ 2).boundary F \ P)) (L : Set W),
      IsSmoothRelMulticurve P D.carrier → D.crossings = ∅ →
      Directed.IsRelFramingOf I univ ξ L (s '' D.carrier) → ∃ m : ℤ,
        (Φ ∘ₗ e.toLinearMap) (Directed.RelSkeinModule.mk o univ ξ R A L) =
          (((-(A ^ 3)) ^ m : Rˣ) : R) • DiagramSkeinModule.mk R A D := fun D L hD h0 hL => by
    obtain ⟨L', hL', h⟩ := he D.carrier L (hP ▸ hD) hL
    obtain ⟨m, hm⟩ := hval D L' hD h0 hL'
    exact ⟨m, (congrArg Φ h).trans hm⟩
  refine ⟨Φ ∘ₗ e.toLinearMap, hinj.comp e.injective, hval', fun hfr => le_antisymm ?_ ?_⟩
  · exact (LinearMap.range_comp_le_range _ _).trans hr
  · rw [Submodule.span_le]
    rintro _ ⟨D, hD, h0, rfl⟩
    obtain ⟨C, ⟨hC, hcl⟩, L, hL⟩ := hfr (SmoothRelMulticurveClass.mk D.carrier hD)
    obtain ⟨D', rfl, h0'⟩ := exists_carrier_eq_of_isSmoothRelMulticurve hC
    obtain ⟨m, hm⟩ := hval' D' L hC h0' hL
    have hiso : D'.IsotopicB D := by
      rw [isotopicB_iff_smoothIsotopicRelBoundary hC.even_ncard.1 h0' h0]
      exact (SmoothRelMulticurveClass.mk_eq_mk_iff hC hD).1 hcl
    have h : DiagramSkeinModule.mk R A D' = DiagramSkeinModule.mk R A D :=
      LoopSkein.mk_eq_of_isotopic IsContractibleCurve R A hiso
    refine ⟨(((-(A ^ 3)) ^ (-m) : Rˣ) : R) • Directed.RelSkeinModule.mk o univ ξ R A L, ?_⟩
    rw [map_smul, hm, h, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_smul]

end SharedLemmasB.RelativeDiagrams
