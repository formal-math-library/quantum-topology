/-
Diffeomorphisms carry the signed strips of regular families of paths to each other.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.CarriedStrips
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CarriedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.MapEntries
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CommonRegularPaths
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.StripSigns

/-!
# Carried families of paths

A diffeomorphism carries the circles of one diagram, in any order, to those of another one.  Then
regular families of paths of the second diagram over a marked surface are regular for the first
diagram over the same surface.  The signed strips of the two families commute with the morphism of
the diffeomorphism.

## Main results

* `RefinedNotions.SignedNaturality.isRegularJoining_castPath`: regular families of paths.
* `RefinedNotions.SignedNaturality.hom_comp_circleCarry`: their strips.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FarFloer.Signs FloerAnalysis.Orientation
open FloerTheory.BorderedUniqueness (torus_eq_of_perm)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

section Circles

variable {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
  (h : IsCarriedDiagram P Q Φ) {Y : MarkedSurface Q.Surface} {A' : AnalyticData Q}
  {A : AnalyticData P} (hA : ∀ J, (markedData Y A').IsPath J →
    (markedData (markedThrough h.surface Y) A).IsPath (castPath (S := Y.Carrier) h.d_eq J))

include hA in
/-- Regular families of paths are regular for the circles in another order. -/
theorem isRegularJoining_castPath {K K' : SurfacePath Q Y} {N : ℝ → SurfacePath Q Y}
    (hN : IsRegularJoining (surfaceData Y A') 0 1 (by decide) K K' N) :
    IsRegularJoining (surfaceData (markedThrough h.surface Y) A) 0 1 (by decide)
      (castPath (S := Y.Carrier) h.d_eq K) (castPath (S := Y.Carrier) h.d_eq K')
      fun t => castPath (S := Y.Carrier) h.d_eq (N t) := by
  have hd := h.d_eq
  obtain ⟨π, ρ, hπ, hρ⟩ := h.exists_equiv_circles
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := Q
  obtain rfl : d' = P.d := hd
  have hc : ∀ {c : Circle → P.Surface} {c' : Circle → S'}, range c' = range (Φ ∘ c) →
      range (Y.map ∘ c') = range (Y.map ∘ Φ ∘ c) := fun {c c'} e => by
    rw [range_comp, e, ← range_comp]
  have hT : torus (range ∘ fun i => Y.map ∘ lo' i) =
      torus (range ∘ fun i => Y.map ∘ Φ ∘ P.lower i) := torus_eq_of_perm fun i => hc (hπ i)
  have hU : torus (range ∘ fun i => Y.map ∘ up' i) =
      torus (range ∘ fun i => Y.map ∘ Φ ∘ P.upper i) := torus_eq_of_perm fun i => hc (hρ i)
  have hx : ∀ {x : SymmetricProductSpace Y.Carrier P.d},
      x ∈ torus (range ∘ fun i => Y.map ∘ Φ ∘ P.lower i) ∩
        torus (range ∘ fun i => Y.map ∘ Φ ∘ P.upper i) →
      x ∈ torus (range ∘ fun i => Y.map ∘ lo' i) ∩ torus (range ∘ fun i => Y.map ∘ up' i) :=
    fun {x} hx => by rwa [hT, hU]
  have hw : ∀ {x y u}, IsWhitneyDisk (torus (range ∘ fun i => Y.map ∘ Φ ∘ P.lower i))
      (torus (range ∘ fun i => Y.map ∘ Φ ∘ P.upper i)) x y u →
      IsWhitneyDisk (torus (range ∘ fun i => Y.map ∘ lo' i))
        (torus (range ∘ fun i => Y.map ∘ up' i)) x y u := fun {x y u} h => by rwa [hT, hU]
  have hw' : ∀ {x y u}, IsWhitneyDisk (torus (range ∘ fun i => Y.map ∘ Φ ∘ P.upper i))
      (torus (range ∘ fun i => Y.map ∘ Φ ∘ P.lower i)) x y u →
      IsWhitneyDisk (torus (range ∘ fun i => Y.map ∘ up' i))
        (torus (range ∘ fun i => Y.map ∘ lo' i)) x y u := fun {x y u} h => by rwa [hT, hU]
  have hreg : ∀ {K}, (surfaceData Y A').IsRegularPath 3 0 1 (by decide) K →
      (surfaceData (markedThrough h.surface Y) A).IsRegularPath 3 0 1 (by decide) K := fun {K} hK =>
    ⟨isPath_surfaceData_iff.2 (hA _ (isPath_surfaceData_iff.1 hK.path)),
      fun _ x y u hu hne => isRegularDisc_congr hT hU (hK.regular hK.path ⟨x.1, hx x.2⟩
        ⟨y.1, hx y.2⟩ u ⟨hw hu.1, hu.2⟩ hne),
      fun _ x y u hu hne => isRegularDisc_congr hU hT (hK.regular_reverse
        (isNearlySymmetricPathFor_reverse _ hK.path) ⟨x.1, (hx x.2.symm).symm⟩
          ⟨y.1, (hx y.2.symm).symm⟩ u ⟨hw' hu.1, hu.2⟩ hne)⟩
  refine ⟨hreg hN.bot, hreg hN.top, hN.joins, fun t => ?_, fun x y φ u hu hne => ?_⟩
  · exact isPath_surfaceData_iff.2 (hA _ (isPath_surfaceData_iff.1 (hN.isPath t)))
  · obtain ⟨hac, hwu, -, hol⟩ := hu
    have key : Continuation.IsRegularMember (d := P.d) 3 N (torus (range ∘ fun i => Y.map ∘ lo' i))
        (torus (range ∘ fun i => Y.map ∘ up' i)) x.1 y.1 u :=
      hN.regular ⟨x.1, hx x.2⟩ ⟨y.1, hx y.2⟩ (Quot.mk _ ⟨u, hw hwu⟩) u ⟨hac, hw hwu, rfl, hol⟩ hne
    rwa [hT, hU] at key

end Circles

section Strips

variable {N N' : ℕ} {M : MultiDiagram N} {M' : MultiDiagram N'} {i j : Fin N} {i' j' : Fin N'}
  {hij : i ≠ j} {hij' : i' ≠ j'} {Δ : MultiAnalyticData M} {Δ' : MultiAnalyticData M'}
  {P Q : M.PathOn} {P' Q' : M'.PathOn} {K : ℝ → M.PathOn} {K' : ℝ → M'.PathOn}

/-- The strips of regular families have invertible linearisations. -/
theorem IsRegularJoining.exists_isMemberRep (h : IsRegularJoining Δ i j hij P Q K)
    {x y : M.Generator i j} (t : Strip (M.curve i) (M.curve j) K x y) :
    ∃ r, IsMemberRep K t.1.1 t.2.1 0 r ∧ (noBorder M.d).IsFraming
      (fieldOperator (familyLead r K) r.potential) (stripSections M.d) (stripTargets M.d)
        (stripForms M.d) := by
  obtain ⟨F₀, hF₀⟩ := Orientation.exists_framedTori (M.isCurveFamily_curve i)
    (M.isCurveFamily_curve j) (M.transverse i j hij) (M.pair i j hij).contMDiff_lower
    (M.pair i j hij).contMDiff_upper
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  exact FurtherProofs.ContactClass.exists_isMemberRep_point (D := M.pair i j hij)
    (A := Δ.pairData i j hij) hF₀ (Degeneration.isStraightJoining_of_family (Δ.pairData i j hij)
      h.joins h.isPath) h.joins h.isPath hp ENNReal.ofNat_ne_top t
    (MinusContinuation.isRegularMember_of_mem (A := Δ.pairData i j hij) hp ENNReal.ofNat_ne_top
      h.joins h.isPath h.regular t.2.2)

/-- **The numbers of strips of carried regular families.** -/
theorem HasCarriedSigns.strips_eq_of_isRegularJoining {κ : M.Surface → M'.Surface}
    {χ : ClassCharacter M.Surface M.d} {χ' : ClassCharacter M'.Surface M'.d}
    {ε : M.Generator i j → ℤˣ}
    (H : HasCarriedSigns κ (M.curve i) (M.curve j) χ ε (M'.curve i') (M'.curve j') χ')
    (hK : IsRegularJoining Δ i j hij P Q K) (hK' : IsRegularJoining Δ' i' j' hij' P' Q' K')
    (hi : ∀ t, IntertwinesPaths κ (K t) (K' t)) {x y : M.Generator i j} {x' y' : M'.Generator i' j'}
    (hx : Carries κ x.1 x'.1) (hy : Carries κ y.1 y'.1) {w : M.Surface} {w' : M'.Surface}
    (hw : κ w = w') : strips χ' K' w' x' y' = ε x * ε y * strips χ K w x y :=
  H.strips_eq (Degeneration.isStraightJoining_of_family (Δ.pairData i j hij) hK.joins
    hK.isPath).toIsTamedJoining (Degeneration.isStraightJoining_of_family (Δ'.pairData i' j' hij')
      hK'.joins hK'.isPath).toIsTamedJoining hK.joins.isAlmostComplexFamily
    hK'.joins.isAlmostComplexFamily hi hx hy hw fun t _ => hK.exists_isMemberRep t

end Strips

section Paths

variable {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
  {S : TupleSystem P} {a b : CircleFamily P} {ha : IsDiagramFamily P a}
  {hb : IsDiagramFamily P b} {hx : Crosses a b} {Z : MarkedSurface P.Surface}
  {r q : CirclePath S ha hb hx Z} {S' : TupleSystem Q} {a' b' : CircleFamily Q}
  {ha' : IsDiagramFamily Q a'} {hb' : IsDiagramFamily Q b'} {hx' : Crosses a' b'}
  {Z' : MarkedSurface Q.Surface} {r' q' : CirclePath S' ha' hb' hx' Z'}
  {W : C(P.Surface, Circle)} {W' : C(Q.Surface, Circle)} {m : Fin P.k} {m' : Fin Q.k}
  {h : IsCarried Φ r r'} {h' : IsCarried Φ q q'}
  {hW : AgreeOn Φ (circleSpan a ⊓ circleSpan b) (Bruschlinsky.cls W) (Bruschlinsky.cls W')}

/-- **The strips of carried regular families** commute with the diffeomorphism. -/
theorem hom_comp_circleCarry {κ : Z.Carrier → Z'.Carrier} (hκ : ∀ p, κ (Z.map p) = Z'.map (Φ p))
    {A : AnalyticData (withCircles ha hb hx)} {A' : AnalyticData (withCircles ha' hb' hx')}
    {K : ℝ → SurfacePath (withCircles ha hb hx) Z}
    {K' : ℝ → SurfacePath (withCircles ha' hb' hx') Z'}
    (hK : IsRegularJoining (surfaceData (D := withCircles ha hb hx) Z A) 0 1 (by decide) r.2.1 q.2.1
      K)
    (hK' : IsRegularJoining (surfaceData (D := withCircles ha' hb' hx') Z' A') 0 1 (by decide)
      r'.2.1 q'.2.1 K')
    (hi : ∀ t, IntertwinesPaths κ (K t) (K' t))
    (hf : (circleComplex W m r).IsMap (circleComplex W m q)
      (surfaceStrips (withCircles ha hb hx) W m {x | x.1 ∈ S a b} K))
    (hf' : (circleComplex W' m' r').IsMap (circleComplex W' m' q')
      (surfaceStrips (withCircles ha' hb' hx') W' m' {x | x.1 ∈ S' a' b'} K')) :
    ClassComplex.hom _ hf ≫ circleCarry m m' h' hW =
      circleCarry m m' h hW ≫ ClassComplex.hom _ hf' := by
  obtain ⟨ε, hε⟩ := h.exists_isCarrySign hW
  rw [circleCarry_eq hε, circleCarry_eq hε]
  obtain ⟨κ', hκ', H⟩ := id hε
  obtain rfl : κ' = κ := funext_map (D := P) hκ' hκ
  have := finite_basis_circleComplex W m r
  have := finite_basis_circleComplex W m q
  have := finite_basis_circleComplex W' m' r'
  have := finite_basis_circleComplex W' m' q'
  refine (hε.isCarriedBy h m m').hom_comp_eq_of_entries (hε.isCarriedBy h' m m') hf hf'
    (fun _ _ => ⟨1, fun x v _ _ => ?_⟩) fun x v hv => ?_
  · refine (matrixMap_single_apply _ _ _ _).trans (Eq.trans ?_
      (congrArg (_ * ·) (matrixMap_single_apply _ _ _ _)).symm)
    rw [one_mul, one_mul, Units.val_one, one_mul]
    have hc := carries_markedGenerator h.diagram hκ
    have := H.strips_eq_of_isRegularJoining
      (M := markedMulti (twoFamilies (withCircles ha hb hx)) Z)
      (M' := markedMulti (twoFamilies (withCircles ha' hb' hx')) Z') hK hK' hi (hc x.1) (hc v.1)
      ((hκ _).trans (congrArg Z'.map (h.diagram.basepoint m m')))
    rwa [comp_apply, comp_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  · have hv' := (matrixMap_single_apply _ _ _ _).symm.trans_ne hv
    obtain ⟨t, -⟩ := exists_strip_of_strips_ne_zero (right_ne_zero_of_mul hv')
    exact (hε.isCarriedBy h' m m').exists_eq (x := x) ⟨t.1.1⟩

end Paths

end RefinedNotions.SignedNaturality
