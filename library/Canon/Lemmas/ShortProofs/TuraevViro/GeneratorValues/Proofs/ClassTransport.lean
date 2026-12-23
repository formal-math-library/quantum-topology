/-
Values of bands carried along an isomorphism of surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.MovedValue

/-!
# The value of a band after an isomorphism

The value of a band, counted from a fixed triangulation, is kept by carrying the surface along an
isomorphism and following the cobordism by its mapping cylinder.  So an isomorphism followed by an
isotopy which carries one spine to another carries the value along the one to the value along the
other.  The two triangulations need not be chord-free.

## Main results

* `hasBandValue_transport`: the value carried along an isomorphism.
* `hasBandValue_of_transported_spineMap`: the class step along an isomorphism and an isotopy.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open Set TuraevViro.Surfaces
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {ι : Type} [Fintype ι]
  (Y : ι → Center C)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {Rm : Type} [Finite Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι''] {σ : ι'' → ι}
  {V : Type*} {ΓV : Set (V × V)} {jV : Rm → V × V}
  {N : ClosedOrientedManifold 1} {reversed : Bool} {p : ι → N.carrier}
  {S₀ S₁ S : BordismB (ClosedOrientedManifold.empty 1) N} {W₁ : TwoBordism S₀ S₁}
  {W : TwoBordism S₀ S} {T₀ : SurfaceTriangulation reversed S₀ p}
  {F₀ : (∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)}
  {T : SurfaceTriangulation reversed S₁ p} {ρ : Fin T.triangulation.numVertices → V}

/-- **The value of a band carried along an isomorphism.** -/
theorem hasBandValue_transport (hD : D.1 ≠ 0) (q : CollarDiffeo S₁ S)
    (hW : TwoBordism.Class.mk W =
      TwoBordism.Class.vcomp (TwoBordism.Class.mk W₁) (TwoBordism.Class.ofDiffeo q))
    (h : HasBandValue W₁ T₀ Y r D Sh σ ΓV jV F₀ T ρ) :
    HasBandValue W T₀ Y r D Sh σ ΓV jV F₀ (transportSurface T q) ρ := by
  obtain ⟨j, hband, hs, hj, ⟨K⟩, hval⟩ := h
  obtain ⟨hq, hsq, hFq⟩ := exists_band_copy Y (positiveOrderings_eq T q) T.closure hband hs
  rw [← TwoBordism.Class.mk_relabelTarget] at hW
  obtain ⟨K', hK'⟩ := exists_map_eq_of_equiv k Y r D (TwoBordism.Class.mk_eq_mk_iff.1 hW.symm)
    (relabelTargetTriangulation K q)
  refine ⟨j, hq, hsq, hj, ⟨K'⟩, fun K₂ gr θ => ?_⟩
  rw [TVInvariance.map_eq_map Y r D hD K₂ K', ← hval K gr θ]
  refine LinearMap.ext fun x => ?_
  exact (congrArg (hq.bandFunctional hsq gr θ r.1 D.1⁻¹) ((LinearMap.congr_fun hK' x).trans
    (map_relabelTargetTriangulation K k Y r D q x))).trans (hFq gr θ r.1 D.1⁻¹ _)

/-- **The class step along an isomorphism and an isotopy.**  The closures are spheres cut along
full spines, `g` maps the one spine onto the other with the labels kept, and `q` followed by the
end of the isotopy `G`, fixed on the circles, carries the points of the one spine to those of the
other. -/
theorem hasBandValue_of_transported_spineMap [Nonempty ι] [LinearOrder V] [Infinite V]
    [PreconnectedSpace S.carrier] (hD : D.1 ≠ 0) (hT₀ : T₀.IsChordFree)
    {f : S.carrier → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f) (hfi : Function.Injective f)
    (hfd : ∀ z, Function.Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f z))
    (q : CollarDiffeo S₁ S)
    (hW : TwoBordism.Class.mk W =
      TwoBordism.Class.vcomp (TwoBordism.Class.mk W₁) (TwoBordism.Class.ofDiffeo q))
    {T₂ : SurfaceTriangulation reversed S p} {ρ₂ : Fin T₂.triangulation.numVertices → V}
    (hρ : StrictMono ρ) (hρ₂ : StrictMono ρ₂)
    {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {Γ₂ : Set T₂.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (hfull : IsFullSpine T.closure.toMap (range Sum.inl) Γ)
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl) Γ)
    (hfull₂ : IsFullSpine T₂.closure.toMap (range Sum.inl) Γ₂)
    (hs₂ : IsSphereSpine T₂.closure.toMap (range Sum.inl) Γ₂)
    {g : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart →
      T₂.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hg : IsSpineMap T.closure.toMap (range Sum.inl) Γ T₂.closure.toMap (range Sum.inl) Γ₂ g)
    (hlabel : ∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.edge ∈ Γ →
      ρ₂ (g d).1.1 = ρ d.1.1)
    {G : unitInterval → S.carrier → S.carrier}
    (hG : Continuous fun z : unitInterval × S.carrier => G z.1 z.2)
    (hGb : ∀ t, Function.Bijective (G t)) (hG0 : ∀ z, G 0 z = z)
    (hcirc : ∀ t y, G t (S.outCollar (⟨0, le_rfl⟩, y)) = S.outCollar (⟨0, le_rfl⟩, y))
    (hspine : ∀ a b a' b', ρ a = ρ₂ a' → ρ b = ρ₂ b' → ({ρ a, ρ b} : Finset V) ∈
        {e | ∃ d : T₂.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
          d.edge ∈ Γ₂ ∧ e = {ρ₂ d.1.1, ρ₂ d.1.2}} →
      ∀ (z : stdSimplex ℝ (Fin 2))
        (hz : (stdSimplex.map ![a, b] z : _ → ℝ) ∈ T.triangulation.complex.stdRealization)
        (hz' : (stdSimplex.map ![a', b'] z : _ → ℝ) ∈ T₂.triangulation.complex.stdRealization),
        G 1 (q.toDiffeomorph (T.triangulation.toHomeomorph ⟨_, hz⟩)) =
          T₂.triangulation.toHomeomorph ⟨_, hz'⟩)
    (hΓV : ∀ e ∈ ΓV, e.1 ∈ ρ₂ '' {x | OnSpine T₂.closure.toMap Γ₂ x} ∧
      e.2 ∈ ρ₂ '' {x | OnSpine T₂.closure.toMap Γ₂ x})
    (h : HasBandValue W₁ T₀ Y r D Sh σ ΓV jV F₀ T ρ) :
    HasBandValue W T₀ Y r D Sh σ ΓV jV F₀ T₂ ρ₂ := by
  have hmap : (transportSurface T q).closure.toMap = T.closure.toMap := toMap_copyClosure _ _
  exact hasBandValue_of_isotopic_spineMap Y r D hD hT₀ hf hfi hfd hρ hρ₂
    (T := transportSurface T q) (Γ := Γ) (Γ₂ := Γ₂) (g := g)
    (by rw [hmap]; exact hfull) (by rw [hmap]; exact hs) hfull₂ hs₂ (by rw [hmap]; exact hg)
    hlabel hG hGb hG0 hcirc hspine hΓV (hasBandValue_transport Y r D hD q hW h)

end ShortProofs.TuraevViroExtended
