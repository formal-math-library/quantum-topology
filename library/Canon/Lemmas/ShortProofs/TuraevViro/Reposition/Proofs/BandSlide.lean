/-
Slides of paths of a labelled spine with the value of its band.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.ClassStable
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineBand
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.SpineRim

/-!
# Slides keep the value of a band

The spine of a band in a surface with a planar model consists of paths from the mark `1` and of
the circles.  Where the paths allow a slide of one of them, a slide to a chord with any labels off
the spine gives a surface with the same value of the band.

## Main results

* `exists_slidBand_below`, `exists_slidBand_between`: the slides.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open Set Function Manifold TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open ShortProofs.TuraevViro TuraevViro.Surfaces
open scoped Manifold ContDiff unitInterval

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {ι : Type} [Fintype ι]
  (Y : ι → Center C)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {Rm : Type} [Finite Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι''] {idx : ι'' → ι}
  {V : Type*} [LinearOrder V] [Infinite V] {ΓV : Set (V × V)} {jV : Rm → V × V}
  {N : ClosedOrientedManifold 1} {reversed : Bool} {p : ι → N.carrier}
  {S₀ S : BordismB (ClosedOrientedManifold.empty 1) N} {W : TwoBordism S₀ S}
  {T₀ : SurfaceTriangulation reversed S₀ p}
  {F₀ : (∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)}
  {T : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
  {k' : ℕ} {κ : S.carrier → ℂ} {cen rad : Fin k' → ℝ} {N' : ℕ} {m : Fin N' → ℕ}
  {v : ∀ l, Fin (m l + 1) → Fin T.triangulation.numVertices}
  {α : Fin N' → ℝ → S.carrier} {o : S.carrier} {e' : Fin N' → S.carrier} {a : Fin N' → ℝ}
  {l₀ : Fin N'} {n : ℕ} {z : Fin n → V}

open Classical in
/-- **A branch slid below keeps the value of the band.** -/
theorem exists_slidBand_below [Nonempty ι] [CompactSpace S.carrier]
    [PreconnectedSpace S.carrier] (hD : D.1 ≠ 0)
    (hT₀ : T₀.IsChordFree) {F : S.carrier → ℂ} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 F)
    (hFi : Function.Injective F) (hFd : ∀ z, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) F z))
    (hκ : IsHoledDisc κ cen rad)
    (hκr : rimPoints κ cen rad = range fun y => S.outCollar (⟨0, le_rfl⟩, y))
    (hρ : StrictMono ρ)
    (hfull : IsFullSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV))
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV))
    (hΓV : ∀ e ∈ ΓV, e.1 ∈ ρ '' {x | OnSpine T.closure.toMap
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x} ∧
      e.2 ∈ ρ '' {x | OnSpine T.closure.toMap
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x})
    (hm : ∀ l, 0 < m l) (hv : ∀ l, Function.Injective (v l))
    (hve : ∀ l (a : Fin (m l)),
      ∃ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV ∧
        d.1 = (v l a.castSucc, v l a.succ))
    (hcov : ∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV →
      (∃ l, ∃ a : Fin (m l),
        ({d.1.1, d.1.2} : Finset _) = {v l a.castSucc, v l a.succ}) ∨
      T.OnCircles {d.1.1, d.1.2})
    (hαv : ∀ l,
      IsPathCurve (L := T.triangulation.complex) T.triangulation.toHomeomorph (v l) (α l))
    (hα : ∀ l, IsLowerArc κ cen rad o (e' l) (α l)) (ho : κ o = 1)
    (he' : ∀ l, e' l ∈ rimPoints κ cen rad) (ha : ∀ l, κ (e' l) = a l) (ha₀ : a l₀ < 1)
    (hbranch : ∀ l, l ≠ l₀ → a l ∈ Ioo (a l₀) 1 ∧ ∃ t ∈ Ico (0 : ℝ) 1,
      MapsTo (α l) (Icc 0 t) (α l₀ '' Icc 0 1) ∧ ∀ s ∈ Ioo t 1, α l s ∉ α l₀ '' Icc 0 1)
    (hn : 0 < n) (hz : Function.Injective z)
    (hzw : ∀ l, z l ∉ ρ '' {x | OnSpine T.closure.toMap
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x})
    (h : HasBandValue W T₀ Y r D Sh idx ΓV jV F₀ T ρ) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (π : U → Fin T.triangulation.numVertices)
      (w : List U),
      rimImage π w = {x | OnSpine T.closure.toMap
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x} ∧
      (∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c) ∧
      (pairEdges _ (sides (w.map π)) =
        labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV ∧
      ∃ E : Finset (Finset U), Disc w E ∧ IsImmersed π w E ∧
        ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ E, s ⊆ t.image π) ∧
      HasSlidChord (HasBandValue W T₀ Y r D Sh idx ΓV jV F₀) T ρ π w κ cen rad o e' v α l₀ z := by
  obtain ⟨j, hband, -⟩ := id h
  have hcut := hband.cutRim
  rw [setOf_colours_eq_none] at hcut
  obtain ⟨b₀⟩ := hcut.nonempty_of_spine hs
  obtain ⟨hd, hπ, hDf, hturn, hone, hrim, hedge, hspine, himg,
      hpairs⟩ :=
    hcut.slide_data hfull hs b₀ hκr hve hcov
  let := Fintype.ofFinite (Quotient (Equiv.Perm.SameCycle.setoid (hcut.cutFlip *
    (cutStep T.closure.toMap (range Sum.inl) Sh.next)⁻¹)))
  have hrimV : rimImage (ρ ∘ hcut.cutBelow) (hcut.cutRimList b₀) =
      ρ '' {x | OnSpine T.closure.toMap
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x} := by
    rw [← himg]
    ext x
    simp [rimImage]
  have hP : ΓV ⊆ rimImage (ρ ∘ hcut.cutBelow) (hcut.cutRimList b₀) ×ˢ
      rimImage (ρ ∘ hcut.cutBelow) (hcut.cutRimList b₀) := fun e he => hrimV ▸ hΓV e he
  exact ⟨_, inferInstance, inferInstance, _, _, himg, hturn,
    ⟨hpairs, _, hd, hπ, hDf⟩, hasSlidChord_below hF hFi hFd hρ hd
    hπ hDf hturn hone hκ hrim hm hv hedge hspine hαv hα ho he' ha ha₀ hbranch hn hz
    (fun l => hrimV ▸ hzw l) (isFlipStable_hasBandValue hD hT₀ hP)
    (isMergeStable_hasBandValue hD hT₀ hP) h⟩

open Classical in
/-- **A branch slid between keeps the value of the band.** -/
theorem exists_slidBand_between [Nonempty ι] [CompactSpace S.carrier]
    [PreconnectedSpace S.carrier] (hD : D.1 ≠ 0)
    (hT₀ : T₀.IsChordFree) {F : S.carrier → ℂ} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 F)
    (hFi : Function.Injective F) (hFd : ∀ z, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) F z))
    (hκ : IsHoledDisc κ cen rad)
    (hκr : rimPoints κ cen rad = range fun y => S.outCollar (⟨0, le_rfl⟩, y))
    (hρ : StrictMono ρ)
    (hfull : IsFullSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV))
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV))
    (hΓV : ∀ e ∈ ΓV, e.1 ∈ ρ '' {x | OnSpine T.closure.toMap
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x} ∧
      e.2 ∈ ρ '' {x | OnSpine T.closure.toMap
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x})
    (hm : ∀ l, 0 < m l) (hv : ∀ l, Function.Injective (v l))
    (hve : ∀ l (a : Fin (m l)),
      ∃ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV ∧
        d.1 = (v l a.castSucc, v l a.succ))
    (hcov : ∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV →
      (∃ l, ∃ a : Fin (m l),
        ({d.1.1, d.1.2} : Finset _) = {v l a.castSucc, v l a.succ}) ∨
      T.OnCircles {d.1.1, d.1.2})
    (hαv : ∀ l,
      IsPathCurve (L := T.triangulation.complex) T.triangulation.toHomeomorph (v l) (α l))
    (hα : ∀ l, IsLowerArc κ cen rad o (e' l) (α l)) (ho : κ o = 1)
    (he' : ∀ l, e' l ∈ rimPoints κ cen rad) (ha : ∀ l, κ (e' l) = a l) {l₁ : Fin N'}
    (ha₀ : a l₀ < 1) (hleft : a l₁ < a l₀)
    (happ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α l₁ s ≠ α l₀ t)
    (hbranch : ∀ l, l ≠ l₀ → l ≠ l₁ → a l ∈ Ioo (a l₀) 1 ∧ ∃ t ∈ Ico (0 : ℝ) 1,
      MapsTo (α l) (Icc 0 t) (α l₀ '' Icc 0 1) ∧ ∀ s ∈ Ioo t 1, α l s ∉ α l₀ '' Icc 0 1)
    (hn : 0 < n) (hz : Function.Injective z)
    (hzw : ∀ l, z l ∉ ρ '' {x | OnSpine T.closure.toMap
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x})
    (h : HasBandValue W T₀ Y r D Sh idx ΓV jV F₀ T ρ) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (π : U → Fin T.triangulation.numVertices)
      (w : List U),
      rimImage π w = {x | OnSpine T.closure.toMap
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x} ∧
      (∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c) ∧
      (pairEdges _ (sides (w.map π)) =
        labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV ∧
      ∃ E : Finset (Finset U), Disc w E ∧ IsImmersed π w E ∧
        ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ E, s ⊆ t.image π) ∧
      HasSlidChord (HasBandValue W T₀ Y r D Sh idx ΓV jV F₀) T ρ π w κ cen rad o e' v α l₀ z := by
  obtain ⟨j, hband, -⟩ := id h
  have hcut := hband.cutRim
  rw [setOf_colours_eq_none] at hcut
  obtain ⟨b₀⟩ := hcut.nonempty_of_spine hs
  obtain ⟨hd, hπ, hDf, hturn, hone, hrim, hedge, hspine, himg,
      hpairs⟩ :=
    hcut.slide_data hfull hs b₀ hκr hve hcov
  let := Fintype.ofFinite (Quotient (Equiv.Perm.SameCycle.setoid (hcut.cutFlip *
    (cutStep T.closure.toMap (range Sum.inl) Sh.next)⁻¹)))
  have hrimV : rimImage (ρ ∘ hcut.cutBelow) (hcut.cutRimList b₀) =
      ρ '' {x | OnSpine T.closure.toMap
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) x} := by
    rw [← himg]
    ext x
    simp [rimImage]
  have hP : ΓV ⊆ rimImage (ρ ∘ hcut.cutBelow) (hcut.cutRimList b₀) ×ˢ
      rimImage (ρ ∘ hcut.cutBelow) (hcut.cutRimList b₀) := fun e he => hrimV ▸ hΓV e he
  exact ⟨_, inferInstance, inferInstance, _, _, himg, hturn,
    ⟨hpairs, _, hd, hπ, hDf⟩, hasSlidChord_between hF hFi hFd hρ
    hd hπ hDf hturn hone hκ hrim hm hv hedge hspine hαv hα ho he' ha ha₀ hleft happ hbranch hn hz
    (fun l => hrimV ▸ hzw l) (isFlipStable_hasBandValue hD hT₀ hP)
    (isMergeStable_hasBandValue hD hT₀ hP) h⟩

end ShortProofs.TuraevViroExtended
