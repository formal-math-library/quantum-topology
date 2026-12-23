/-
The state sum of a whiskered class between surfaces glued with one kept triangulation.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassGlue
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Proofs.WhiskeredSquare

/-!
# The square of rules on glued surfaces

Triangulated surfaces glued from triangulations of their parts and one triangulation of the kept
surface, the vertices outside the parts first, are exchanged by the whiskered cobordisms: the
state sum of the whiskered class is that of a cylinder followed by the map of the replacement of
one part by the other.  Hence rules on such surfaces that the replacements keep are kept by the
state sums of the whiskered classes.

## Main definitions

* `IsExactGluing`: a triangulation glued from those of a part and of the kept surface.

## Main results

* `exists_whiskered_map`: the state sum of a whiskered class.
-/

open scoped Manifold ContDiff
open Set Function Manifold BordismB TuraevViro TuraevViro.Excision

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N P : ClosedOrientedManifold 1} {reversed : Bool} {ι ι' : Type}
  {p : ι → N.carrier} {p' : ι' → P.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {l : BordismB N P}

/-- The triangulation `U` of `A` contains `T` by `e` and `R` by `iR` with their points, has `T`
as a full subcomplex, and the vertices outside `T` come before those of `T`. -/
structure IsExactGluing {A : BordismB (ClosedOrientedManifold.empty 1) P}
    (T : SurfaceTriangulation reversed S p) (R : TriangulationB l.carrier)
    (U : SurfaceTriangulation reversed A p') (a₁ : S.carrier → A.carrier)
    (a₂ : l.carrier → A.carrier)
    (e : Fin T.triangulation.numVertices → Fin U.triangulation.numVertices)
    (iR : Fin R.numVertices → Fin U.triangulation.numVertices) : Prop where
  strictMono_part : StrictMono e
  image_part_mem : ∀ s ∈ T.triangulation.faces, s.image e ∈ U.triangulation.faces
  point_part : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
    (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
    (hy : (stdSimplex.map e x : Fin U.triangulation.numVertices → ℝ) ∈
      U.triangulation.complex.stdRealization),
    U.triangulation.toHomeomorph ⟨_, hy⟩ = a₁ (T.triangulation.toHomeomorph ⟨_, hx⟩)
  full_part : ∀ u : Finset (Fin T.triangulation.numVertices),
    u.image e ∈ U.triangulation.faces → u ∈ T.triangulation.faces
  strictMono_kept : StrictMono iR
  image_kept_mem : ∀ s ∈ R.faces, s.image iR ∈ U.triangulation.faces
  point_kept : ∀ (x : stdSimplex ℝ (Fin R.numVertices))
    (hx : (x : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization)
    (hy : (stdSimplex.map iR x : Fin U.triangulation.numVertices → ℝ) ∈
      U.triangulation.complex.stdRealization),
    U.triangulation.toHomeomorph ⟨_, hy⟩ = a₂ (R.toHomeomorph ⟨_, hx⟩)
  kept_lt : ∀ x, iR x ∉ range e → ∀ z, iR x < e z

section StateSum

open CategoryTheory MonoidalCategory TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- **The state sum of a whiskered class** between exactly glued surfaces with one kept
triangulation is that of a cylinder followed by the map of a replacement of the parts, which
keeps the vertices of the kept part. -/
theorem exists_whiskered_map {η : TwoBordism.Class S S'} {W : BordismB.TwoBordism S S'}
    (hW : TwoBordism.Class.mk W = η) {T : SurfaceTriangulation reversed S p}
    {T' : SurfaceTriangulation reversed S' p} (K : CobordismTriangulation W T T')
    {R : TriangulationB l.carrier} {U₀ U : SurfaceTriangulation reversed (glue S l) p'}
    {U' : SurfaceTriangulation reversed (glue S' l) p'} (hagree : U₀.AgreeOnCircles U)
    (hno : U₀.HaveNoCommonChord U)
    {e : Fin T.triangulation.numVertices → Fin U.triangulation.numVertices}
    {e' : Fin T'.triangulation.numVertices → Fin U'.triangulation.numVertices}
    {iR : Fin R.numVertices → Fin U.triangulation.numVertices}
    {iR' : Fin R.numVertices → Fin U'.triangulation.numVertices}
    (hg : IsExactGluing T R U (glueL S l) (glueR S l) e iR)
    (hg' : IsExactGluing T' R U' (glueL S' l) (glueR S' l) e' iR') :
    ∃ (X₀ : BordismB.TwoBordism (glue S l) (glue S l)) (L : CobordismTriangulation X₀ U₀ U)
      (X₁ : BordismB.TwoBordism (glue S l) (glue S' l)) (K₁ : CobordismTriangulation X₁ U₀ U'),
      TwoBordism.Class.mk X₀ = TwoBordism.Class.id (glue S l) ∧
      TwoBordism.Class.mk X₁ = TwoBordism.Class.hglue η (TwoBordism.Class.id l) ∧
      ∃ (mM : ℕ) (M : PreAbstractSimplicialComplex (Fin mM))
        (q : Fin U.triangulation.numVertices → Fin mM)
        (q' : Fin U'.triangulation.numVertices → Fin mM)
        (g : Fin K.triangulation.numVertices → Fin mM)
        (hrep : IsReplacement K.relative U.closure U'.closure M e e' q q' g),
        (∀ Y : ι' → Center C, K₁.relative.map k Y r D =
          hrep.partialMap k Y r D ∘ₗ L.relative.map k Y r D) ∧
        (∀ x, q (iR x) = q' (iR' x)) ∧
        IsPartSwap T.triangulation.complex.toPreAbstractSimplicialComplex
          {s | T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s}
          T'.triangulation.complex.toPreAbstractSimplicialComplex
          {s | T'.triangulation.IsPositiveOrdering (orientBy reversed S'.orientation) s}
          U.triangulation.complex.toPreAbstractSimplicialComplex
          {s | U.triangulation.IsPositiveOrdering (orientBy reversed (glue S l).orientation) s}
          U'.triangulation.complex.toPreAbstractSimplicialComplex
          {s | U'.triangulation.IsPositiveOrdering (orientBy reversed (glue S' l).orientation) s}
          K.triangulation.complex.toPreAbstractSimplicialComplex M e e' K.relative.source
          K.relative.target q q' g := by
  obtain ⟨X, hX, Z, K₁, mM, M, q, q', g, hrep, f, pM, hc, hext⟩ := exists_whiskered_square
    (isGluing_glueL_glueR S l) (isGluing_glueL_glueR S' l) W K hagree hno hg.strictMono_part
    hg.image_part_mem hg.point_part hg.full_part hg.strictMono_kept hg.image_kept_mem
    hg.point_kept hg.kept_lt hg'.strictMono_part hg'.image_part_mem hg'.point_part
    hg'.strictMono_kept hg'.image_kept_mem hg'.point_kept hg'.kept_lt
  subst hW
  exact ⟨_, Z, X, K₁, rfl, hX, mM, M, q, q', g, hrep,
    fun Y => (hc.partialMap_comp_map k Y r D).symm, hext⟩

end StateSum

end ShortProofs.TuraevViroExtended
