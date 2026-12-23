/-
Changes of the lower circles of a surface with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CircleHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.SideLowerHoms

/-!
# Changes of the lower circles with signs

Three families of circles of a system of tuples, the first two of which are lower circles, have
changes of the lower circles.  They are isomorphisms of the signed groups of all paths and commute
with the isomorphisms of paths and with the identifications over different marked surfaces.

## Main definitions

* `RefinedNotions.SignedNaturality.circleLowerHom`: changes of the lower circles.

## Main results

* `RefinedNotions.SignedNaturality.circleLowerHom_eq`: the changes for regular paths.
* `RefinedNotions.SignedNaturality.circleTransport_comp_circleLowerHom`: other marked surfaces.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {E : PointedDiagram} (W : C(E.Surface, Circle)) (m : Fin E.k) {S : TupleSystem E}

section Maps

variable {c : Fin 3 → CircleFamily E} (h : IsSided m .hat S c {0, 1} {2})
  {Z : MarkedSurface E.Surface}

/-- The changes of the lower circles of three families. -/
abbrev circleLowerMap
    (r : PathDatum (D := h.choose.multi.pair 1 2 (by decide)) (h.choose.gens S 1 2) Z)
    (q : PathDatum (D := h.choose.multi.pair 0 2 (by decide)) (h.choose.gens S 0 2) Z) :
    (surfaceComplex (h.choose.multi.pair 1 2 (by decide)) W m (h.choose.gens S 1 2)
      r.2.1).group ⟶ (surfaceComplex (h.choose.multi.pair 0 2 (by decide)) W m
        (h.choose.gens S 0 2) q.2.1).group :=
  sideLowerHom h.choose_spec W (by simp) (by simp) (by simp) (show (0 : Fin 3) ≠ 1 by decide)
    (by decide) (by decide) r q

end Maps

variable {a a' b : CircleFamily E} {ha : IsDiagramFamily E a} {ha' : IsDiagramFamily E a'}
  {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a' b}
  {Z : MarkedSurface E.Surface} (h : IsSided m .hat S ![a', a, b] {0, 1} {2})

/-- A change of the lower circles. -/
def circleLowerHom (r : CirclePath S ha hb hx Z) (q : CirclePath S ha' hb hx' Z) :
    (circleComplex W m r).group ⟶ (circleComplex W m q).group :=
  circleLowerMap W m h r q

/-- Changes of the lower circles are isomorphisms. -/
theorem isIso_circleLowerHom (r : CirclePath S ha hb hx Z) (q : CirclePath S ha' hb hx' Z) :
    IsIso (circleLowerHom W m h r q) :=
  isIso_sideLowerHom h.choose_spec W (i := 0) (j := 1) (l := 2) _ _ _ _ _ _

/-- Changes of the lower circles after changes of the path. -/
theorem circlePathIso_comp_circleLowerHom {hk hS} (r r' : CirclePath S ha hb hx Z)
    (q : CirclePath S ha' hb hx' Z) :
    (circlePathIso W m hk hS r r').hom ≫ circleLowerHom W m h r' q =
      circleLowerHom W m h r q :=
  signedPathIso_comp_sideLowerHom h.choose_spec W (i := 0) (j := 1) (l := 2) _ _ _ _ _ _ hS r
    r' q

/-- Changes of the lower circles before changes of the path. -/
theorem circleLowerHom_comp_circlePathIso {hk hS} (r : CirclePath S ha hb hx Z)
    (q q' : CirclePath S ha' hb hx' Z) :
    circleLowerHom W m h r q ≫ (circlePathIso W m hk hS q q').hom =
      circleLowerHom W m h r q' :=
  sideLowerHom_comp_signedPathIso h.choose_spec W (i := 0) (j := 1) (l := 2) _ _ _ _ _ _ hS r
    q q'

/-- Changes of the lower circles commute with the identifications. -/
theorem circleTransport_comp_circleLowerHom {Y : MarkedSurface E.Surface} {hk hS hord hS' hord'}
    (r : CirclePath S ha hb hx Y) (r' : CirclePath S ha hb hx Z) (q : CirclePath S ha' hb hx' Y)
    (q' : CirclePath S ha' hb hx' Z) :
    (circleTransport W m hk hS hord r r').hom ≫ circleLowerHom W m h r' q' =
      circleLowerHom W m h r q ≫ (circleTransport W m hk hS' hord' q q').hom :=
  signedTransport_comp_sideLowerHom h.choose_spec W (i := 0) (j := 1) (l := 2) _ _ _ _ _ _ hord
    hord' r r' q q'

/-- **The change of the lower circles** of regular paths, for any families with these three. -/
theorem circleLowerHom_eq {N : ℕ} {c : Fin N → CircleFamily E} (hc : AreFamilies E c)
    {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {Δ : MultiAnalyticData hc.multi}
    {T : Set (Fin N)} (h : IsSided m .hat S ![c i, c j, c l] {0, 1} {2}) (hi : i ∈ T) (hj : j ∈ T)
    (hl : l ∉ T)
    {r : CirclePath S (hc.isDiagramFamily j) (hc.isDiagramFamily l) (hc.crosses j l hjl) Z}
    {q : CirclePath S (hc.isDiagramFamily i) (hc.isDiagramFamily l) (hc.crosses i l hil) Z}
    (hr : (markedMultiData (M := hc.multi) Z Δ).IsRegularPath 3 j l hjl r.2.1)
    (hq : (markedMultiData (M := hc.multi) Z Δ).IsRegularPath 3 i l hil q.2.1)
    {φ : (circleComplex W m r).group ⟶ (circleComplex W m q).group}
    (hφ : IsSurfaceLowerHom (M := hc.multi) W T m hij hjl hil (hc.gens S j l) (hc.gens S i l) Δ
      r.2.1 q.2.1 φ) : circleLowerHom W m h r q = φ := by
  have he := injective_vec₃ hij hjl hil
  have hn : 2 ≤ 3 := by norm_num
  have hce : c ∘ ![i, j, l] = ![c i, c j, c l] := funext fun x => by fin_cases x <;> rfl
  have h' : IsSided m .hat S (c ∘ ![i, j, l]) {0, 1} {2} := hce ▸ h
  have key : ∀ {c₁ : Fin 3 → CircleFamily E} (e₁ : c ∘ ![i, j, l] = c₁)
      (h₁ : IsSided m .hat S c₁ {0, 1} {2}), HEq (fun r q => circleLowerMap W m h' (Z := Z) r q)
        fun r q => circleLowerMap W m h₁ (Z := Z) r q := by
    rintro _ rfl _
    rfl
  have e : circleLowerMap W m h' (Z := Z) r q = circleLowerMap W m h (Z := Z) r q :=
    congrFun (congrFun (eq_of_heq (key hce h)) r) q
  have hr' := isRegularPath_marked_face (M := hc.multi) he hn (a := 1) (b := 2)
    (hab := by decide) hr
  have hq' := isRegularPath_marked_face (M := hc.multi) he hn (a := 0) (b := 2)
    (hab := by decide) hq
  have hφ' := (IsSurfaceLowerHom.congr (M := hc.multi) (T' := ![i, j, l] '' {0, 1}) hi hj hl
    (by simp [image_pair]) (by simp [image_pair]) (by simp [image_pair, hil.symm, hjl.symm]) hφ)
  have hφ'' := IsSurfaceLowerHom.face (M := hc.multi) he hn (a := 0) (b := 1) (c := 2)
    (hab := by decide) (hbc := by decide) (hac := by decide) hφ'
  exact e.symm.trans (sideLowerHom_eq h'.choose_spec W _ _ _ _ _ _ hr' hq' hφ'')

end RefinedNotions.SignedNaturality
