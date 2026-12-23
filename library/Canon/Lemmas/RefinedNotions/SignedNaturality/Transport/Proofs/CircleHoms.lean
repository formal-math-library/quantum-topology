/-
The theory of circles of signed groups.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CircleComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SurfaceFaces
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.SideHoms

/-!
# Morphisms of circles with signs

For two families of circles of a system of tuples there are isomorphisms of the signed groups of
their paths.  If hat tops of the last two of three families make unique morphisms over every marked
surface, there are morphisms for all paths.  They commute with the isomorphisms of paths.  In
particular there are changes of the upper circles.

## Main definitions

* `RefinedNotions.SignedNaturality.circlePathIso`, `RefinedNotions.SignedNaturality.circleTransport`: the
  isomorphisms of paths.
* `RefinedNotions.SignedNaturality.circleHom`: the morphisms of hat tops.
* `RefinedNotions.SignedNaturality.circleUpperHom`: changes of the upper circles.

## Main results

* `RefinedNotions.SignedNaturality.circleHom_eq`, `RefinedNotions.SignedNaturality.circleUpperHom_eq`: the
  morphisms of regular paths.
* `RefinedNotions.SignedNaturality.circleTransport_comp_circleHom`,
  `RefinedNotions.SignedNaturality.circleTransport_comp_circleUpperHom`: other marked surfaces.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {E : PointedDiagram} (W : C(E.Surface, Circle)) (m : Fin E.k) {S : TupleSystem E}

section Pair

variable {a b : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hx : CurveFamily.Crosses a b} (hk : E.k = 1)

/-- The isomorphism of two paths of two families of circles. -/
def circlePathIso (hS : IsDiscSetting (withCircles ha hb hx) .hat {x | x.1 ∈ S a b})
    {Z : MarkedSurface E.Surface} (r q : CirclePath S ha hb hx Z) :
    (circleComplex W m r).group ≅ (circleComplex W m q).group :=
  signedPathIso (D := withCircles ha hb hx) W m hk hS r q

/-- The identification of two paths over any marked surfaces. -/
def circleTransport (hS : IsClassClosed (withCircles ha hb hx) {x | x.1 ∈ S a b})
    (hord : HasDomainOrder (withCircles ha hb hx) {x | x.1 ∈ S a b}) {Y Z : MarkedSurface E.Surface}
    (r : CirclePath S ha hb hx Y) (q : CirclePath S ha hb hx Z) :
    (circleComplex W m r).group ≅ (circleComplex W m q).group :=
  signedTransport (D := withCircles ha hb hx) W m hk hS hord r q

/-- The identifications compose. -/
theorem circleTransport_trans {hS : IsClassClosed (withCircles ha hb hx) {x | x.1 ∈ S a b}}
    {hord : HasDomainOrder (withCircles ha hb hx) {x | x.1 ∈ S a b}}
    {X Y Z : MarkedSurface E.Surface} (r : CirclePath S ha hb hx X) (q : CirclePath S ha hb hx Y)
    (p : CirclePath S ha hb hx Z) :
    circleTransport W m hk hS hord r q ≪≫ circleTransport W m hk hS hord q p =
      circleTransport W m hk hS hord r p :=
  signedTransport_trans (D := withCircles ha hb hx) W m hk hS hord r q p

/-- Over one marked surface the identifications are the isomorphisms of paths. -/
theorem circleTransport_eq_pathIso {hS : IsClassClosed (withCircles ha hb hx) {x | x.1 ∈ S a b}}
    {hord : HasDomainOrder (withCircles ha hb hx) {x | x.1 ∈ S a b}}
    {hS' : IsDiscSetting (withCircles ha hb hx) .hat {x | x.1 ∈ S a b}}
    {Z : MarkedSurface E.Surface} (r q : CirclePath S ha hb hx Z) :
    circleTransport W m hk hS hord r q = circlePathIso W m hk hS' r q :=
  signedTransport_eq_pathIso (D := withCircles ha hb hx) W m hk hS hord hS' r q

end Pair

section Homs

variable {S' : TupleSystem E}

/-- Hat tops of the last two of three families of circles make unique morphisms between the
generators `S` and `S'`, over every marked surface. -/
structure HasCircleHoms (W : C(E.Surface, Circle)) (m : Fin E.k) (S S' : TupleSystem E)
    (c : Fin 3 → CircleFamily E) : Prop where
  /-- The families are in general position. -/
  areFamilies : AreFamilies E c
  /-- The corner of the triangles. -/
  isUpperCorner : IsUpperCorner areFamilies.multi m (areFamilies.gens S 0 1)
    (areFamilies.gens S' 0 2)
  /-- The morphisms. -/
  hasChangedHoms (X : MarkedSurface E.Surface) : HasChangedHoms
    (D := markedMulti areFamilies.multi X) (sideTwist (M := areFamilies.multi) W {0} X) m (i := 0)
      (j := 1) (l := 2) (by decide) (by decide) (by decide)
      (markedPoint areFamilies.multi X 0 1 '' areFamilies.gens S 0 1)
      (markedPoint areFamilies.multi X 0 2 '' areFamilies.gens S' 0 2)

variable {W m}

/-- The morphisms of three families. -/
abbrev HasCircleHoms.hom {c : Fin 3 → CircleFamily E} (h : HasCircleHoms W m S S' c)
    {Z : MarkedSurface E.Surface}
    (r : PathDatum (D := h.areFamilies.multi.pair 0 1 (by decide)) (h.areFamilies.gens S 0 1) Z)
    (q : PathDatum (D := h.areFamilies.multi.pair 0 2 (by decide)) (h.areFamilies.gens S' 0 2) Z) :
    (surfaceComplex (h.areFamilies.multi.pair 0 1 (by decide)) W m (h.areFamilies.gens S 0 1)
      r.2.1).group ⟶ (surfaceComplex (h.areFamilies.multi.pair 0 2 (by decide)) W m
        (h.areFamilies.gens S' 0 2) q.2.1).group :=
  upperPathHom h.hasChangedHoms h.isUpperCorner r q

variable {a b b' : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'}
  {Z : MarkedSurface E.Surface} (h : HasCircleHoms W m S S' ![a, b, b'])

/-- **The morphism of hat tops** of two families of circles. -/
def circleHom (r : CirclePath S ha hb hx Z) (q : CirclePath S' ha hb' hx' Z) :
    (circleComplex W m r).group ⟶ (circleComplex W m q).group :=
  h.hom r q

/-- Morphisms of hat tops after changes of the path. -/
theorem circlePathIso_comp_circleHom {hk hS} (r r' : CirclePath S ha hb hx Z)
    (q : CirclePath S' ha hb' hx' Z) :
    (circlePathIso W m hk hS r r').hom ≫ circleHom h r' q = circleHom h r q :=
  signedPathIso_comp_upperPathHom h.hasChangedHoms h.isUpperCorner hk hS r r' q

/-- Morphisms of hat tops before changes of the path. -/
theorem circleHom_comp_circlePathIso {hk hS} (r : CirclePath S ha hb hx Z)
    (q q' : CirclePath S' ha hb' hx' Z) :
    circleHom h r q ≫ (circlePathIso W m hk hS q q').hom = circleHom h r q' :=
  upperPathHom_comp_signedPathIso h.hasChangedHoms h.isUpperCorner hk hS r q q'

/-- Morphisms of hat tops commute with the identifications. -/
theorem circleTransport_comp_circleHom {Y : MarkedSurface E.Surface} {hk hS hord hS' hord'}
    (r : CirclePath S ha hb hx Y) (r' : CirclePath S ha hb hx Z) (q : CirclePath S' ha hb' hx' Y)
    (q' : CirclePath S' ha hb' hx' Z) :
    (circleTransport W m hk hS hord r r').hom ≫ circleHom h r' q' =
      circleHom h r q ≫ (circleTransport W m hk hS' hord' q q').hom :=
  signedTransport_comp_upperPathHom h.hasChangedHoms h.isUpperCorner hk hord hord' r r' q q'

/-- **The morphism of hat tops** of regular paths, for any families with these three. -/
theorem circleHom_eq {N : ℕ} {c : Fin N → CircleFamily E} (hc : AreFamilies E c) {i j l : Fin N}
    {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {Δ : MultiAnalyticData hc.multi} {T : Set (Fin N)}
    (h : HasCircleHoms W m S S' ![c i, c j, c l]) (hi : i ∈ T) (hj : j ∉ T) (hl : l ∉ T)
    {r : CirclePath S (hc.isDiagramFamily i) (hc.isDiagramFamily j) (hc.crosses i j hij) Z}
    {q : CirclePath S' (hc.isDiagramFamily i) (hc.isDiagramFamily l) (hc.crosses i l hil) Z}
    (hr : (markedMultiData (M := hc.multi) Z Δ).IsRegularPath 3 i j hij r.2.1)
    (hq : (markedMultiData (M := hc.multi) Z Δ).IsRegularPath 3 i l hil q.2.1)
    {φ : (circleComplex W m r).group ⟶ (circleComplex W m q).group}
    (hφ : IsSurfaceUpperHom (M := hc.multi) W T m hij hjl hil (hc.gens S i j) (hc.gens S' i l) Δ
      r.2.1 q.2.1 φ) : circleHom h r q = φ := by
  have he := injective_vec₃ hij hjl hil
  have hn : 2 ≤ 3 := by norm_num
  have hce : c ∘ ![i, j, l] = ![c i, c j, c l] := funext fun x => by fin_cases x <;> rfl
  have h' : HasCircleHoms W m S S' (c ∘ ![i, j, l]) := hce ▸ h
  have key : ∀ {c₁ : Fin 3 → CircleFamily E} (e₁ : c ∘ ![i, j, l] = c₁)
      (h₁ : HasCircleHoms W m S S' c₁), HEq (fun r q => h'.hom (Z := Z) r q)
        fun r q => h₁.hom (Z := Z) r q := by
    rintro _ rfl _
    rfl
  have e : h'.hom (Z := Z) r q = h.hom (Z := Z) r q :=
    congrFun (congrFun (eq_of_heq (key hce h)) r) q
  have hr' := isRegularPath_marked_face (M := hc.multi) he hn (a := 0) (b := 1)
    (hab := by decide) hr
  have hq' := isRegularPath_marked_face (M := hc.multi) he hn (a := 0) (b := 2)
    (hab := by decide) hq
  have hφ' := (IsSurfaceUpperHom.congr (M := hc.multi) (T' := ![i, j, l] '' {0}) hi hj hl (by simp)
    (by simp [hij.symm]) (by simp [hil.symm]) hφ)
  have hφ'' := IsSurfaceUpperHom.face (M := hc.multi) he hn (a := 0) (b := 1) (c := 2)
    (hab := by decide) (hbc := by decide) (hac := by decide) hφ'
  exact e.symm.trans (upperPathHom_eq h'.hasChangedHoms h'.isUpperCorner hr' hq' hφ'')

end Homs

section Upper

/-- Three families of a system of tuples, the last two of which are upper circles. -/
theorem hasCircleHoms_of_isSided {c : Fin 3 → CircleFamily E}
    (h : IsSided m .hat S c {0} {1, 2}) : HasCircleHoms W m S S c := by
  obtain ⟨hc, H⟩ := h
  have h₁ : (1 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := .inl rfl
  have h₂ : (2 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := .inr rfl
  exact ⟨hc, (hasChangedHoms_of_isSideSetting H W (mem_singleton 0) h₁ h₂ (by decide)
    (by decide) (by decide)).corner, fun X => hasChangedHoms_of_isSideSetting (H.marked X) _
      (mem_singleton 0) h₁ h₂ _ _ _⟩

variable {a b b' : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'}
  {Z : MarkedSurface E.Surface} (h : IsSided m .hat S ![a, b, b'] {0} {1, 2})

/-- **A change of the upper circles.** -/
def circleUpperHom (r : CirclePath S ha hb hx Z) (q : CirclePath S ha hb' hx' Z) :
    (circleComplex W m r).group ⟶ (circleComplex W m q).group :=
  circleHom (hasCircleHoms_of_isSided W m h) r q

/-- Changes of the upper circles are isomorphisms. -/
theorem isIso_circleUpperHom (r : CirclePath S ha hb hx Z) (q : CirclePath S ha hb' hx' Z) :
    IsIso (circleUpperHom W m h r q) :=
  isIso_sideUpperHom h.choose_spec W (i := 0) (j := 1) (l := 2) rfl (.inl rfl) (.inr rfl)
    (by decide) (by decide) (by decide)

/-- Changes of the upper circles after changes of the path. -/
theorem circlePathIso_comp_circleUpperHom {hk hS} (r r' : CirclePath S ha hb hx Z)
    (q : CirclePath S ha hb' hx' Z) :
    (circlePathIso W m hk hS r r').hom ≫ circleUpperHom W m h r' q =
      circleUpperHom W m h r q :=
  circlePathIso_comp_circleHom _ r r' q

/-- Changes of the upper circles before changes of the path. -/
theorem circleUpperHom_comp_circlePathIso {hk hS} (r : CirclePath S ha hb hx Z)
    (q q' : CirclePath S ha hb' hx' Z) :
    circleUpperHom W m h r q ≫ (circlePathIso W m hk hS q q').hom =
      circleUpperHom W m h r q' :=
  circleHom_comp_circlePathIso _ r q q'

/-- Changes of the upper circles commute with the identifications. -/
theorem circleTransport_comp_circleUpperHom {Y : MarkedSurface E.Surface} {hk hS hord hS' hord'}
    (r : CirclePath S ha hb hx Y) (r' : CirclePath S ha hb hx Z) (q : CirclePath S ha hb' hx' Y)
    (q' : CirclePath S ha hb' hx' Z) :
    (circleTransport W m hk hS hord r r').hom ≫ circleUpperHom W m h r' q' =
      circleUpperHom W m h r q ≫ (circleTransport W m hk hS' hord' q q').hom :=
  circleTransport_comp_circleHom _ r r' q q'

/-- **The change of the upper circles** of regular paths, for any families with these three. -/
theorem circleUpperHom_eq {N : ℕ} {c : Fin N → CircleFamily E} (hc : AreFamilies E c)
    {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {Δ : MultiAnalyticData hc.multi}
    {T : Set (Fin N)} (h : IsSided m .hat S ![c i, c j, c l] {0} {1, 2}) (hi : i ∈ T) (hj : j ∉ T)
    (hl : l ∉ T)
    {r : CirclePath S (hc.isDiagramFamily i) (hc.isDiagramFamily j) (hc.crosses i j hij) Z}
    {q : CirclePath S (hc.isDiagramFamily i) (hc.isDiagramFamily l) (hc.crosses i l hil) Z}
    (hr : (markedMultiData (M := hc.multi) Z Δ).IsRegularPath 3 i j hij r.2.1)
    (hq : (markedMultiData (M := hc.multi) Z Δ).IsRegularPath 3 i l hil q.2.1)
    {φ : (circleComplex W m r).group ⟶ (circleComplex W m q).group}
    (hφ : IsSurfaceUpperHom (M := hc.multi) W T m hij hjl hil (hc.gens S i j) (hc.gens S i l) Δ
      r.2.1 q.2.1 φ) : circleUpperHom W m h r q = φ :=
  circleHom_eq hc _ hi hj hl hr hq hφ

end Upper

end RefinedNotions.SignedNaturality
