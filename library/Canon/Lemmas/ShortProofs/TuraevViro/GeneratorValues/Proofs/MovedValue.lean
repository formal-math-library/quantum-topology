/-
The functional of a band after the value of an isotopic map of surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.SpineDisc
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Naturality
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.Proofs.AbsorbedCylinder
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.Proofs.Push
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.MappingCylinder
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Surface

/-!
# Bands after the value of an isotopic map

An isomorphism of surfaces followed by an isotopy fixed on the circles carries a spine of a
chord-free triangulation to a spine of another one with the same shape.  Then the functional of a
band along the second spine, after the value of the isomorphism, is that of the band along the
first spine.  The end of the isotopy after the isomorphism need not be smooth.

## Main results

* `exists_bandFunctional_comp_of_isotopic_spine`: the statement.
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
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {ι : Type}
  (Y : ι → Center C)

section Copy

variable {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {P P₁ : Set (Fin 3 → Fin n)}
  {v : ι → Fin n}

/-- The cell decomposition of a copy is that of the closure. -/
theorem toMap_copyClosure (hP : P = P₁) (S : DiscClosure K P v) :
    (copyClosure hP S).toMap = S.toMap := by
  subst hP
  rfl

variable {Rm : Type} [Finite Rm] {κ : Type*} [Fintype κ] {Sh : BandShape C Rm κ} {σ : κ → ι}
  {Γ : Set K.OrdEdge} {j : Rm → K.Dart}

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- A copy has the bands of the closure, with their functionals. -/
theorem exists_band_copy (hP : P = P₁) (S : DiscClosure K P v)
    (h : IsBandIn Sh S.toMap S.orientation S.base (S.colours Y) Γ j fun i => Sum.inr (σ i))
    (hs : h.cutRim.IsCutSphere k C S.orientation S.base) :
    ∃ (h' : IsBandIn Sh (copyClosure hP S).toMap (copyClosure hP S).orientation
        (copyClosure hP S).base ((copyClosure hP S).colours Y) Γ j fun i => Sum.inr (σ i))
      (hs' : h'.cutRim.IsCutSphere k C (copyClosure hP S).orientation (copyClosure hP S).base),
      ∀ gr θ (r : SimpleClass C → k) (w : k) x,
        h'.bandFunctional hs' gr θ r w (copyEquiv k hP S Y x) =
          h.bandFunctional hs gr θ r w x := by
  subst hP
  exact ⟨h, hs, fun _ _ _ _ _ => rfl⟩

end Copy

variable (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {Rm : Type} [Finite Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι''] {σ : ι'' → ι}
  {V : Type*} [LinearOrder V] [Infinite V]
  {N : ClosedOrientedManifold 1} {reversed : Bool} {p : ι → N.carrier}
  {S₀ S : BordismB (ClosedOrientedManifold.empty 1) N}
  {T₀ : SurfaceTriangulation reversed S₀ p} {T₂ : SurfaceTriangulation reversed S p}
  {ρ₀ : Fin T₀.triangulation.numVertices → V} {ρ₂ : Fin T₂.triangulation.numVertices → V}
  {Γ₀ : Set T₀.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
  {Γ₂ : Set T₂.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
  {g : T₀.triangulation.complex.toPreAbstractSimplicialComplex.Dart →
    T₂.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
  {j : Rm → T₀.triangulation.complex.toPreAbstractSimplicialComplex.Dart}

open Classical in
/-- **The functional of a band after the value of an isotopic map.**  The isomorphism `q` followed
by an isotopy `G` fixed on the circles carries the spine `Γ₀` to the spine `Γ₂` by the map `g` of
darts with the labels and the points kept. -/
theorem exists_bandFunctional_comp_of_isotopic_spine [Fintype ι] [Nonempty ι]
    [PreconnectedSpace S.carrier] (hD : D.1 ≠ 0) (hT₀ : T₀.IsChordFree)
    {f : S.carrier → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f) (hfi : Function.Injective f)
    (hfd : ∀ z, Function.Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f z))
    (q : CollarDiffeo S₀ S) (G : unitInterval → S.carrier → S.carrier)
    (hG : Continuous fun z : unitInterval × S.carrier => G z.1 z.2)
    (hbij : ∀ t, Function.Bijective (G t)) (h0 : ∀ z, G 0 z = z)
    (hcirc : ∀ t y, G t (S.outCollar (⟨0, le_rfl⟩, y)) = S.outCollar (⟨0, le_rfl⟩, y))
    (hρ₀ : StrictMono ρ₀) (hρ₂ : StrictMono ρ₂)
    (hfull₀ : IsFullSpine T₀.closure.toMap (range Sum.inl) Γ₀)
    (hs₀ : IsSphereSpine T₀.closure.toMap (range Sum.inl) Γ₀)
    (hfull₂ : IsFullSpine T₂.closure.toMap (range Sum.inl) Γ₂)
    (hs₂ : IsSphereSpine T₂.closure.toMap (range Sum.inl) Γ₂)
    (hg : IsSpineMap T₀.closure.toMap (range Sum.inl) Γ₀ T₂.closure.toMap (range Sum.inl) Γ₂ g)
    (hlabel : ∀ d : T₀.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.edge ∈ Γ₀ →
      ρ₂ (g d).1.1 = ρ₀ d.1.1)
    (hspine : ∀ a b a' b', ρ₀ a = ρ₂ a' → ρ₀ b = ρ₂ b' →
      ({ρ₀ a, ρ₀ b} : Finset V) ∈
        {e | ∃ d : T₂.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
          d.edge ∈ Γ₂ ∧ e = {ρ₂ d.1.1, ρ₂ d.1.2}} →
      ∀ (z : stdSimplex ℝ (Fin 2))
        (hz : (stdSimplex.map ![a, b] z : _ → ℝ) ∈ T₀.triangulation.complex.stdRealization)
        (hz' : (stdSimplex.map ![a', b'] z : _ → ℝ) ∈ T₂.triangulation.complex.stdRealization),
        G 1 (q.toDiffeomorph (T₀.triangulation.toHomeomorph ⟨_, hz⟩)) =
          T₂.triangulation.toHomeomorph ⟨_, hz'⟩)
    (h : IsBandIn Sh T₀.closure.toMap T₀.closure.orientation T₀.closure.base (T₀.closure.colours Y)
      Γ₀ j fun i => Sum.inr (σ i))
    (hs : h.cutRim.IsCutSphere k C T₀.closure.orientation T₀.closure.base) :
    ∃ (h₂ : IsBandIn Sh T₂.closure.toMap T₂.closure.orientation T₂.closure.base
        (T₂.closure.colours Y) Γ₂ (g ∘ j) fun i => Sum.inr (σ i))
      (hc₂ : h₂.cutRim.IsCutSphere k C T₂.closure.orientation T₂.closure.base),
      ∀ (W : TwoBordism S₀ S), TwoBordism.Class.mk W = TwoBordism.Class.ofDiffeo q →
        ∀ (K : CobordismTriangulation W T₀ T₂) gr θ,
          ∀ x ∈ LinearMap.range (T₀.closure.projector k Y ⟨r.1, r.2.1⟩),
            h₂.bandFunctional hc₂ gr θ r.1 D.1⁻¹ (K.relative.map k Y r D x) =
              h.bandFunctional hs gr θ r.1 D.1⁻¹ x := by
  obtain ⟨W, hW⟩ := (TwoBordism.Class.ofDiffeo q).exists_rep
  -- a triangulated cylinder followed by `q`, moved along the isotopy
  obtain ⟨E, Kid, hE, hid⟩ := exists_absorbed_cylinder k T₀ r D hD hT₀
    fun Y' _ he => layerEnds_stateSum k Y' ⟨r.1, r.2.1⟩ D he
  obtain ⟨K', hK'⟩ := exists_value_vcomp_ofDiffeo k Y r D Kid q
    (W := W) (by rw [hE, TwoBordism.Class.id_vcomp]; exact hW)
  -- the spine by labels
  set ΓV : Set (V × V) := {e | ∃ d ∈ Γ₀, (ρ₀ d.1.1, ρ₀ d.1.2) = e}
  have hΓ₀ : labelledEdges T₀.triangulation.complex.toPreAbstractSimplicialComplex ρ₀ ΓV = Γ₀ := by
    ext e
    exact ⟨fun ⟨d, hd, he⟩ => (Subtype.ext (Prod.ext (hρ₀.injective (congrArg Prod.fst he))
      (hρ₀.injective (congrArg Prod.snd he))) : d = e) ▸ hd, fun he => ⟨e, he, rfl⟩⟩
  have hlab : ∀ d : T₀.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.edge ∈ Γ₀ →
      ρ₂ (g d).1.1 = ρ₀ d.1.1 ∧ ρ₂ (g d).1.2 = ρ₀ d.1.2 := fun d hd => by
    refine ⟨hlabel d hd, ?_⟩
    have e := hlabel _ (show (T₀.closure.toMap.flip d).edge ∈ Γ₀ by
      rw [show (T₀.closure.toMap.flip d).edge = d.edge from T₀.closure.toMap.edge_flip_eq d]
      exact hd)
    rw [hg.flip_eq d hd] at e
    exact e
  have hΓ₂ : labelledEdges T₂.triangulation.complex.toPreAbstractSimplicialComplex ρ₂ ΓV = Γ₂ := by
    ext e
    obtain ⟨d', hd'⟩ : ∃ d' : T₂.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        d'.1 = e.1 := ⟨⟨e.1, e.2.1.ne, e.2.2⟩, rfl⟩
    have hde : d'.edge = e := Subtype.ext
      ((congrArg Subtype.val (dif_pos (show d'.1.1 < d'.1.2 from hd' ▸ e.2.1))).trans hd')
    constructor
    · rintro ⟨e₀, he₀, heq⟩
      obtain ⟨d, hd⟩ : ∃ d : T₀.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
          d.1 = e₀.1 := ⟨⟨e₀.1, e₀.2.1.ne, e₀.2.2⟩, rfl⟩
      have hde₀ : d.edge = e₀ := Subtype.ext
        ((congrArg Subtype.val (dif_pos (show d.1.1 < d.1.2 from hd ▸ e₀.2.1))).trans hd)
      have hd₀ : d.edge ∈ Γ₀ := hde₀ ▸ he₀
      obtain ⟨h₁, h₂⟩ := hlab d hd₀
      have hgd : g d = d' := Subtype.ext (hd'.symm ▸ Prod.ext
        (hρ₂.injective (h₁.trans (hd ▸ congrArg Prod.fst heq)))
        (hρ₂.injective (h₂.trans (hd ▸ congrArg Prod.snd heq))))
      have hmem : d'.edge ∈ Γ₂ := hgd ▸ hg.edge_mem d hd₀
      exact hde ▸ hmem
    · intro he
      obtain ⟨d, hd, hgd⟩ := hg.surj d' (show d'.edge ∈ Γ₂ from hde ▸ he)
      obtain ⟨h₁, h₂⟩ := hlab d hd
      have hlt : d.1.1 < d.1.2 := hρ₀.lt_iff_lt.1 (by
        rw [← h₁, ← h₂, hgd, hd']
        exact hρ₂ e.2.1)
      refine ⟨d.edge, hd, ?_⟩
      rw [show d.edge.1 = d.1 from congrArg Subtype.val (dif_pos hlt), ← h₁, ← h₂, hgd, hd']
  -- the band of the carried copy and its value after the cylinder
  have hcopy : ∀ Γ, Γ = Γ₀ → ∃ (h' : IsBandIn Sh (transportSurface T₀ q).closure.toMap
      (transportSurface T₀ q).closure.orientation (transportSurface T₀ q).closure.base
      ((transportSurface T₀ q).closure.colours Y) Γ j fun i => Sum.inr (σ i))
      (hs' : h'.cutRim.IsCutSphere k C (transportSurface T₀ q).closure.orientation
        (transportSurface T₀ q).closure.base),
      ∀ gr θ (r : SimpleClass C → k) (w : k) x,
        h'.bandFunctional hs' gr θ r w (transportEquiv T₀ q k Y x) =
          h.bandFunctional hs gr θ r w x := by
    rintro Γ rfl
    exact exists_band_copy Y (positiveOrderings_eq T₀ q) T₀.closure h hs
  obtain ⟨hq, hsq, hFq⟩ := hcopy _ hΓ₀
  have hval : HasBandValue W T₀ Y r D Sh σ ΓV (fun b => (ρ₀ (j b).1.1, ρ₀ (j b).1.2))
      (fun gr θ => (hq.bandFunctional hsq gr θ r.1 D.1⁻¹).comp (K'.relative.map k Y r D))
      (transportSurface T₀ q) ρ₀ :=
    ⟨j, hq, hsq, fun b => rfl, ⟨K'⟩,
      fun K₂ gr θ => by rw [TVInvariance.map_eq_map Y r D hD K₂ K']; rfl⟩
  -- the class step
  have hΓV : ∀ e ∈ ΓV, e.1 ∈ ρ₂ '' {x | OnSpine T₂.closure.toMap Γ₂ x} ∧
      e.2 ∈ ρ₂ '' {x | OnSpine T₂.closure.toMap Γ₂ x} := by
    rintro e ⟨e₀, he₀, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d : T₀.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        d.1 = e₀.1 := ⟨⟨e₀.1, e₀.2.1.ne, e₀.2.2⟩, rfl⟩
    have hde₀ : d.edge = e₀ := Subtype.ext
      ((congrArg Subtype.val (dif_pos (show d.1.1 < d.1.2 from hd ▸ e₀.2.1))).trans hd)
    have hd₀ : d.edge ∈ Γ₀ := hde₀ ▸ he₀
    obtain ⟨h₁, h₂⟩ := hlab d hd₀
    refine ⟨⟨_, ⟨g d, rfl, hg.edge_mem d hd₀⟩, by rw [← hd]; exact h₁⟩,
      ⟨_, ⟨T₂.closure.toMap.flip (g d), rfl, ?_⟩, by rw [← hd]; exact h₂⟩⟩
    rw [T₂.closure.toMap.edge_flip_eq]
    exact hg.edge_mem d hd₀
  obtain ⟨j₂, hb₂, hsb₂, hj₂, ⟨K₂⟩, hF₂⟩ :=
    hasBandValue_of_isotopic_spineMap Y r D hD hT₀ hf hfi hfd hρ₀ hρ₂
      (T := transportSurface T₀ q) (Γ := Γ₀) (Γ₂ := Γ₂) (g := g)
      (by rw [show (transportSurface T₀ q).closure.toMap = _ from toMap_copyClosure _ _]
          exact hfull₀)
      (by rw [show (transportSurface T₀ q).closure.toMap = _ from toMap_copyClosure _ _]
          exact hs₀)
      hfull₂ hs₂
      (by rw [show (transportSurface T₀ q).closure.toMap = _ from toMap_copyClosure _ _]
          exact hg)
      hlabel hG hbij h0 hcirc hspine hΓV hval
  obtain rfl : j₂ = g ∘ j := funext fun b => by
    obtain ⟨h₁, h₂⟩ := hlab (j b) (h.cutRim.edge_rim b)
    exact Subtype.ext (Prod.ext (hρ₂.injective ((congrArg Prod.fst (hj₂ b)).trans h₁.symm))
      (hρ₂.injective ((congrArg Prod.snd (hj₂ b)).trans h₂.symm)))
  suffices key : ∀ (Γ : Set T₂.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge),
      labelledEdges T₂.triangulation.complex.toPreAbstractSimplicialComplex ρ₂ ΓV = Γ →
      ∃ (h₂ : IsBandIn Sh T₂.closure.toMap T₂.closure.orientation T₂.closure.base
          (T₂.closure.colours Y) Γ (g ∘ j) fun i => Sum.inr (σ i))
        (hc₂ : h₂.cutRim.IsCutSphere k C T₂.closure.orientation T₂.closure.base),
        ∀ (W : TwoBordism S₀ S), TwoBordism.Class.mk W = TwoBordism.Class.ofDiffeo q →
          ∀ (K : CobordismTriangulation W T₀ T₂) gr θ,
            ∀ x ∈ LinearMap.range (T₀.closure.projector k Y ⟨r.1, r.2.1⟩),
              h₂.bandFunctional hc₂ gr θ r.1 D.1⁻¹ (K.relative.map k Y r D x) =
                h.bandFunctional hs gr θ r.1 D.1⁻¹ x from key _ hΓ₂
  rintro Γ rfl
  refine ⟨hb₂, hsb₂, fun W' hW' K gr θ x hx => ?_⟩
  have hfix' : T₀.closure.projector k Y ⟨r.1, r.2.1⟩ x = x :=
    (mem_range_projector_iff k _ _ (categoryDim_ne_zero k D.2 hD) Y _).1 hx
  rw [TVInvariance.map_eq_of_mk_eq_mk Y r D hD (hW'.trans hW.symm) K K₂]
  have e₂ := LinearMap.congr_fun (hF₂ K₂ gr θ) x
  simp only [LinearMap.comp_apply] at e₂
  rw [e₂]
  have hmapx : K'.relative.map k Y r D x = transportEquiv T₀ q k Y x := by
    refine (congrArg _ hfix'.symm).trans ?_
    refine (LinearMap.congr_fun (projector_comp_map k K'.relative Y r D hD) x).symm.trans ?_
    refine (hK' x).trans (congrArg _ ?_)
    exact (LinearMap.congr_fun (hid Y) x).trans hfix'
  rw [hmapx]
  exact hFq gr θ r.1 D.1⁻¹ x

end ShortProofs.TuraevViroExtended
