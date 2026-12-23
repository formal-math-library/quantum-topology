/-
Identifications with the objects of reference families.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.CircleTheory
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.Potentials

/-!
# Identifications with the objects of reference families

In a theory of circles the object of a path for two families of circles is identified with that of
two reference families: the upper circles are changed first, then the lower ones, then the complex
structure of the surface.  These identifications commute with changes of the path, of the circles
and of the complex structure.

## Main definition

* `RefinedNotions.SignedNaturality.CircleTheory.potential`: the identifications.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding potential
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality.CircleTheory

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {C : Type u} [Category.{v} C]
variable {E : PointedDiagram} {m : Fin E.k} {S : TupleSystem E} (K : CircleTheory f m C)
  {a b a' b' : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {ha' : IsDiagramFamily E a'} {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b}
  {hx' : CurveFamily.Crosses a' b'} {hy : CurveFamily.Crosses a b'} {Y Z : MarkedSurface E.Surface}

/-- The identifications of paths do not change with those over one marked surface before them. -/
theorem pathIso_comp_transport {hk hS hS' hord} (r r' : CirclePath S ha hb hx Y)
    (q : CirclePath S ha hb hx Z) :
    (K.pathIso hk hS' r r').hom ≫ (K.transport hk hS hord r' q).hom =
      (K.transport hk hS hord r q).hom := by
  rw [← K.transport_trans r r' q, K.transport_eq_pathIso (hS' := hS')]
  rfl

variable (h₁ : IsSided m f S ![a, b, b'] {0} {1, 2})
  (h₂ : IsSided m .minus S ![a', a, b'] {0, 1} {2})

/-- The identification of the complex of a path of the families `a` and `b` with that of a path of
reference families `a'` and `b'`: the upper circles are changed first, then the lower ones, then the
complex structure of the surface. -/
def potential (r : CirclePath S ha hb hx Z) (t : CirclePath S ha' hb' hx' Y) :
    K.obj r ⟶ K.obj t :=
  have q : CirclePath S ha hb' (h₂.choose.crosses 1 2 (by decide)) Z :=
    (nonempty_pathDatum _ _).some
  have s : CirclePath S ha' hb' hx' Z := (nonempty_pathDatum _ _).some
  have h := h₂.isStrong (i := 0) (j := 2) (by simp) (by simp)
  K.upperHom h₁ r q ≫ K.lowerHom (h₂.of_minus f) q s ≫
    (K.transport h₂.choose_spec.one h.1 h.2 s t).hom

/-- The paths in between do not matter. -/
theorem potential_eq (r : CirclePath S ha hb hx Z) (t : CirclePath S ha' hb' hx' Y)
    (q : CirclePath S ha hb' hy Z) (s : CirclePath S ha' hb' hx' Z) :
    K.potential h₁ h₂ r t = K.upperHom h₁ r q ≫ K.lowerHom (h₂.of_minus f) q s ≫
      (K.transport h₂.choose_spec.one
        (h₂.isStrong (i := 0) (j := 2) (by simp) (by simp)).1
        (h₂.isStrong (i := 0) (j := 2) (by simp) (by simp)).2 s t).hom :=
  have one := h₁.choose_spec.one
  comp_comp_eq_of_comp (K.upperHom_comp_pathIso h₁ (hk := one)
      (hS := h₁.isDiscSetting (i := 0) (j := 2) (by simp) (by simp)) r q _)
    (K.pathIso_comp_lowerHom (h₂.of_minus f) q _ _)
    (K.lowerHom_comp_pathIso (h₂.of_minus f) (hk := one)
      (hS := (h₂.of_minus f).isDiscSetting (i := 0) (j := 2) (by simp) (by simp)) q s _)
    (K.pathIso_comp_transport s _ t)

/-- **The identifications commute with continuation maps.** -/
theorem pathIso_comp_potential (r r' : CirclePath S ha hb hx Z) (t : CirclePath S ha' hb' hx' Y) :
    (K.pathIso h₁.choose_spec.one
      (h₁.isDiscSetting (i := 0) (j := 1) (by simp) (by simp)) r r').hom ≫ K.potential h₁ h₂ r' t =
        K.potential h₁ h₂ r t := by
  obtain ⟨q⟩ : Nonempty (CirclePath S ha hb' (h₂.choose.crosses 1 2 (by decide)) Z) :=
    nonempty_pathDatum _ _
  obtain ⟨s⟩ : Nonempty (CirclePath S ha' hb' hx' Z) := nonempty_pathDatum _ _
  exact comp_eq_of_comp (K.potential_eq h₁ h₂ r' t q s) (K.potential_eq h₁ h₂ r t q s)
    (K.pathIso_comp_upperHom h₁ r r' q)

/-- The identifications are isomorphisms. -/
theorem isIso_potential (r : CirclePath S ha hb hx Z) (t : CirclePath S ha' hb' hx' Y) :
    IsIso (K.potential h₁ h₂ r t) := by
  have q : CirclePath S ha hb' (h₂.choose.crosses 1 2 (by decide)) Z :=
    (nonempty_pathDatum _ _).some
  have s : CirclePath S ha' hb' hx' Z := (nonempty_pathDatum _ _).some
  rw [K.potential_eq h₁ h₂ r t q s]
  exact IsIso.comp_isIso' (K.isIso_upperHom h₁ r q)
    (IsIso.comp_isIso' (K.isIso_lowerHom (h₂.of_minus f) q s) (Iso.isIso_hom _))

/-- **The identifications commute with changes of the complex structure**, also with those that are
known only after a change of the upper circles. -/
theorem comp_potential_of_comp {r : CirclePath S ha hb hx Y} {r' : CirclePath S ha hb hx Z}
    {Y' : MarkedSurface E.Surface} (t : CirclePath S ha' hb' hx' Y') (q : CirclePath S ha hb' hy Y)
    (q' : CirclePath S ha hb' hy Z) {g : K.obj r ⟶ K.obj r'}
    (hg : g ≫ K.upperHom h₁ r' q' = K.upperHom h₁ r q ≫
      (K.transport h₂.choose_spec.one
        (h₂.isStrong (i := 1) (j := 2) (by simp) (by simp)).1
        (h₂.isStrong (i := 1) (j := 2) (by simp) (by simp)).2 q q').hom) :
    g ≫ K.potential h₁ h₂ r' t = K.potential h₁ h₂ r t := by
  obtain ⟨s⟩ : Nonempty (CirclePath S ha' hb' hx' Y) := nonempty_pathDatum _ _
  obtain ⟨s'⟩ : Nonempty (CirclePath S ha' hb' hx' Z) := nonempty_pathDatum _ _
  exact comp_eq_of_squares (K.potential_eq h₁ h₂ r' t q' s') (K.potential_eq h₁ h₂ r t q s) hg
    (K.transport_comp_lowerHom h₂ q q' s s') (congrArg Iso.hom (K.transport_trans s s' t))

/-- **The identifications commute with changes of the upper circles.** -/
theorem upperHom_comp_potential {c : CircleFamily E} {hc : IsDiagramFamily E c}
    {hy : CurveFamily.Crosses a c} (h : IsSided m f S ![a, b, c, b'] {0} {1, 2, 3})
    (h₀ : IsSided m f S ![a, b, c] {0} {1, 2}) (h₁' : IsSided m f S ![a, c, b'] {0} {1, 2})
    (r : CirclePath S ha hb hx Z) (r' : CirclePath S ha hc hy Z) (t : CirclePath S ha' hb' hx' Y) :
    K.upperHom h₀ r r' ≫ K.potential h₁' h₂ r' t = K.potential h₁ h₂ r t := by
  obtain ⟨q⟩ : Nonempty (CirclePath S ha hb' (h₂.choose.crosses 1 2 (by decide)) Z) :=
    nonempty_pathDatum _ _
  obtain ⟨s⟩ : Nonempty (CirclePath S ha' hb' hx' Z) := nonempty_pathDatum _ _
  exact comp_eq_of_comp (K.potential_eq h₁' h₂ r' t q s) (K.potential_eq h₁ h₂ r t q s)
    (K.upperHom_comp h h₀ h₁' h₁ r r' q)

/-- **The identifications commute with changes of the lower circles.** -/
theorem lowerHom_comp_potential {c : CircleFamily E} {hc : IsDiagramFamily E c}
    {hy : CurveFamily.Crosses c b} (h : IsSided m f S ![c, a, b, b'] {0, 1} {2, 3})
    (h' : IsSided m .minus S ![a', c, a, b'] {0, 1, 2} {3})
    (h₀ : IsSided m f S ![c, a, b] {0, 1} {2})
    (h₁' : IsSided m f S ![c, b, b'] {0} {1, 2}) (h₂' : IsSided m .minus S ![a', c, b'] {0, 1} {2})
    (r : CirclePath S ha hb hx Z) (r' : CirclePath S hc hb hy Z) (t : CirclePath S ha' hb' hx' Y) :
    K.lowerHom h₀ r r' ≫ K.potential h₁' h₂' r' t = K.potential h₁ h₂ r t := by
  obtain ⟨q⟩ : Nonempty (CirclePath S ha hb' (h₂.choose.crosses 1 2 (by decide)) Z) :=
    nonempty_pathDatum _ _
  obtain ⟨q'⟩ : Nonempty (CirclePath S hc hb' (h₂'.choose.crosses 1 2 (by decide)) Z) :=
    nonempty_pathDatum _ _
  obtain ⟨s⟩ : Nonempty (CirclePath S ha' hb' hx' Z) := nonempty_pathDatum _ _
  have h₃ : IsSided m f S ![c, a, b'] {0, 1} {2} :=
    h.triple (i := 0) (j := 1) (l := 3) (by decide) (by decide) (by decide) (by simp) (by simp)
  exact comp_eq_of_square (K.potential_eq h₁' h₂' r' t q' s) (K.potential_eq h₁ h₂ r t q s)
    (K.lowerHom_comp_upperHom h h₀ h₁' h₁ h₃ r r' q q')
    (K.lowerHom_comp (h'.of_minus f) h₃ (h₂'.of_minus f) (h₂.of_minus f) q q' s)

end RefinedNotions.SignedNaturality.CircleTheory
