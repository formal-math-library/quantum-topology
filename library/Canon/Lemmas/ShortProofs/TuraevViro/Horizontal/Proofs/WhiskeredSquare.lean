/-
The state sum of a whiskering between prescribed glued surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Proofs.PrescribedTarget
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Proofs.WhiskeredClass

/-!
# The square of a whiskering

Between glued triangulations with a common triangulation of the kept surface, a triangulated
cobordism of the parts gives a triangulated whiskering, in the whiskered class, whose state sum is
that of a cylinder followed by the map of the replacement of the part
(`IsPartialComposite.partialMap_comp_map`).

## Main results

* `exists_whiskered_square`: the triangulated whiskering, in its class.
-/

open scoped Manifold ContDiff
open Set Function Manifold BordismB TuraevViro TuraevViro.Excision

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N P : ClosedOrientedManifold 1} {reversed : Bool} {ι ι' : Type}
  {p : ι → N.carrier} {p' : ι' → P.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {l : BordismB N P}
  {A B : BordismB (ClosedOrientedManifold.empty 1) P}
  {a₁ : S.carrier → A.carrier} {a₂ : l.carrier → A.carrier}
  {b₁ : S'.carrier → B.carrier} {b₂ : l.carrier → B.carrier}

/-- **The square of a whiskering.**  The cobordism ends in the prescribed glued surface, has the
class of the whiskering and is the partial composite of a cylinder and the replacement, which
keeps the vertices of the kept part and swaps the parts. -/
theorem exists_whiskered_square (hA : BordismB.IsGluing S l A a₁ a₂)
    (hB : BordismB.IsGluing S' l B b₁ b₂) (W : BordismB.TwoBordism S S')
    {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}
    (K : CobordismTriangulation W T T') {U₀ U : SurfaceTriangulation reversed A p'}
    {U' : SurfaceTriangulation reversed B p'} (hagree : U₀.AgreeOnCircles U)
    (hno : U₀.HaveNoCommonChord U)
    {e : Fin T.triangulation.numVertices → Fin U.triangulation.numVertices} (he : StrictMono e)
    (heU : ∀ s ∈ T.triangulation.faces, s.image e ∈ U.triangulation.faces)
    (hep : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map e x : Fin U.triangulation.numVertices → ℝ) ∈
        U.triangulation.complex.stdRealization),
      U.triangulation.toHomeomorph ⟨_, hy⟩ = a₁ (T.triangulation.toHomeomorph ⟨_, hx⟩))
    (hTU : ∀ u : Finset (Fin T.triangulation.numVertices),
      u.image e ∈ U.triangulation.faces → u ∈ T.triangulation.faces)
    {R : TriangulationB l.carrier} {iR : Fin R.numVertices → Fin U.triangulation.numVertices}
    (hiR : StrictMono iR) (hiRU : ∀ s ∈ R.faces, s.image iR ∈ U.triangulation.faces)
    (hiRp : ∀ (x : stdSimplex ℝ (Fin R.numVertices))
      (hx : (x : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization)
      (hy : (stdSimplex.map iR x : Fin U.triangulation.numVertices → ℝ) ∈
        U.triangulation.complex.stdRealization),
      U.triangulation.toHomeomorph ⟨_, hy⟩ = a₂ (R.toHomeomorph ⟨_, hx⟩))
    (hlow : ∀ x, iR x ∉ range e → ∀ z, iR x < e z)
    {e' : Fin T'.triangulation.numVertices → Fin U'.triangulation.numVertices}
    (he' : StrictMono e')
    (he'U : ∀ s ∈ T'.triangulation.faces, s.image e' ∈ U'.triangulation.faces)
    (he'p : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map e' x : Fin U'.triangulation.numVertices → ℝ) ∈
        U'.triangulation.complex.stdRealization),
      U'.triangulation.toHomeomorph ⟨_, hy⟩ = b₁ (T'.triangulation.toHomeomorph ⟨_, hx⟩))
    {iR' : Fin R.numVertices → Fin U'.triangulation.numVertices} (hiR' : StrictMono iR')
    (hiR'U : ∀ s ∈ R.faces, s.image iR' ∈ U'.triangulation.faces)
    (hiR'p : ∀ (x : stdSimplex ℝ (Fin R.numVertices))
      (hx : (x : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization)
      (hy : (stdSimplex.map iR' x : Fin U'.triangulation.numVertices → ℝ) ∈
        U'.triangulation.complex.stdRealization),
      U'.triangulation.toHomeomorph ⟨_, hy⟩ = b₂ (R.toHomeomorph ⟨_, hx⟩))
    (hlow' : ∀ x, iR' x ∉ range e' → ∀ z, iR' x < e' z) :
    ∃ X : BordismB.TwoBordism A B,
      TwoBordism.Class.mk X =
          TwoBordism.Class.hcomp hA hB (TwoBordism.Class.mk W) (TwoBordism.Class.id l) ∧
        ∃ (Z : CobordismTriangulation (TwoBordism.cylinder A) U₀ U)
          (K₁ : CobordismTriangulation X U₀ U') (m : ℕ)
          (M : PreAbstractSimplicialComplex (Fin m))
          (q : Fin U.triangulation.numVertices → Fin m)
          (q' : Fin U'.triangulation.numVertices → Fin m)
          (g : Fin K.triangulation.numVertices → Fin m)
          (hrep : IsReplacement K.relative U.closure U'.closure M e e' q q' g)
          (f : Fin Z.triangulation.numVertices → Fin K₁.triangulation.numVertices)
          (pM : Fin m → Fin K₁.triangulation.numVertices),
          IsPartialComposite K₁.relative Z.relative hrep f pM ∧
          (∀ x, q (iR x) = q' (iR' x)) ∧
          IsPartSwap T.triangulation.complex.toPreAbstractSimplicialComplex
            {s | T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s}
            T'.triangulation.complex.toPreAbstractSimplicialComplex
            {s | T'.triangulation.IsPositiveOrdering (orientBy reversed S'.orientation) s}
            U.triangulation.complex.toPreAbstractSimplicialComplex
            {s | U.triangulation.IsPositiveOrdering (orientBy reversed A.orientation) s}
            U'.triangulation.complex.toPreAbstractSimplicialComplex
            {s | U'.triangulation.IsPositiveOrdering (orientBy reversed B.orientation) s}
            K.triangulation.complex.toPreAbstractSimplicialComplex M e e' K.relative.source
            K.relative.target q q' g := by
  obtain ⟨X, j, j', h, hX⟩ := exists_whiskering hA hB W
  obtain ⟨Z, hZ⟩ := exists_cylinder_full hA hagree hno he heU hep hTU
  obtain ⟨K₁, m, M, q, q', g, hrep, f, pM, hc⟩ := exists_whiskered_cobordism_to h K Z he heU hep
    hiR hiRU hiRp hlow he' he'U he'p hiR' hiR'U hiR'p hlow' fun u hu _ => hZ u hu
  exact ⟨X, hX, Z, K₁, m, M, q, q', g, hrep, f, pM, hc⟩

end ShortProofs.TuraevViroExtended
