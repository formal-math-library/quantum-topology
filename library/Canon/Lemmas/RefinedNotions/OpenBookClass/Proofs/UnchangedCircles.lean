/-
Paths over marked surfaces whose complexes in the hat flavour are identified by the identity.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.PositiveCurves.Proofs.JoinedTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.CircleSystem

/-!
# Unchanged complexes in the system of related circles

In the transitive system of related families of circles two paths over marked surfaces, for the
same circles, may have one complex in the hat flavour, identified by the identity of the chains.
This holds when the triangle maps to a strong pair of families are the same.

## Main definition

* `RefinedNotions.OpenBookClass.IsUnchanged`: two paths with this property.

## Main result

* `RefinedNotions.OpenBookClass.isUnchanged_of_isUpperRule`: paths with the same triangle maps.
-/

open CategoryTheory Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ENNReal Topology

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- An isomorphism between complexes on the same chains with the same differential is that of the
identity if it respects two isomorphisms with the class of one map to complexes that are identified
by the identity. -/
theorem exists_hom_eq_id_of_comp {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {U a a' : Module.End R M} {V b b' : Module.End R N}
    {g : (⟨M, U, a⟩ : VariableComplex.{0, 0} R) ≅ ⟨M, U, a'⟩}
    {f : (⟨M, U, a⟩ : VariableComplex.{0, 0} R) ≅ ⟨N, V, b⟩}
    {f' : (⟨M, U, a'⟩ : VariableComplex.{0, 0} R) ≅ ⟨N, V, b'⟩}
    {k : (⟨N, V, b⟩ : VariableComplex.{0, 0} R) ≅ ⟨N, V, b'⟩} (e : g ≪≫ f' = f ≪≫ k) (ha : a = a')
    {φ : M →ₗ[R] N}
    (hf : ∃ h, f.hom = VariableComplex.homMk (C := ⟨M, U, a⟩) (C' := ⟨N, V, b⟩) φ h)
    (hf' : ∃ h, f'.hom = VariableComplex.homMk (C := ⟨M, U, a'⟩) (C' := ⟨N, V, b'⟩) φ h)
    (hk : ∃ h, k.hom = VariableComplex.homMk (C := ⟨N, V, b⟩) (C' := ⟨N, V, b'⟩)
      (LinearMap.id (R := R) (M := N)) h) :
    ∃ h, g.hom = VariableComplex.homMk (C := ⟨M, U, a⟩) (C' := ⟨M, U, a'⟩)
      (LinearMap.id (R := R) (M := M)) h := by
  subst ha
  obtain ⟨l, hk⟩ := hk
  obtain rfl : b = b' := l.2
  obtain ⟨_, hf⟩ := hf
  obtain ⟨_, hf'⟩ := hf'
  obtain rfl : f = f' := Iso.ext (hf.trans hf'.symm)
  obtain rfl : k = Iso.refl _ := Iso.ext hk
  obtain rfl : g = Iso.refl _ := by simpa using congrArg (· ≪≫ f.symm) e
  exact ⟨.id, rfl⟩

variable {E : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {S : TupleSystem E}
  {Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ : CircleFamily E} (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
  (v : CircleVertex m .hat S Q a₀ b₀) {X Y Z : MarkedSurface E.Surface}

/-- The identification of the complexes of two paths for the circles of the vertex `v` is the class
of the identity of the chains. -/
def IsUnchanged (r : CirclePath S v.isLower v.isUpper v.crosses X)
    (r' : CirclePath S v.isLower v.isUpper v.crosses Y) : Prop :=
  ∃ h, (vertexIso hQ hR { v with surface := X, path := r }
    { v with surface := Y, path := r' }).hom = VariableComplex.homMk (C := circleComplex m .hat r)
      (C' := circleComplex m .hat r') (LinearMap.id (R := ZMod 2)
        (M := {x : (withCircles v.isLower v.isUpper v.crosses).Generator |
          x.1 ∈ S v.lower v.upper} × Flavour.hat.levels →₀ ZMod 2)) h

variable {hQ hR v} {r : CirclePath S v.isLower v.isUpper v.crosses X}
  {r' : CirclePath S v.isLower v.isUpper v.crosses Y}
  {r'' : CirclePath S v.isLower v.isUpper v.crosses Z}

/-- The identification of a vertex with itself is the identity. -/
theorem vertexIso_self (u : CircleVertex m .hat S Q a₀ b₀) : vertexIso hQ hR u u = Iso.refl _ := by
  have h := congrArg ((vertexIso hQ hR u u).symm ≪≫ ·) (vertexIso_trans hQ hR u u u)
  simpa using h

/-- The identification of a path with itself. -/
theorem IsUnchanged.refl (r : CirclePath S v.isLower v.isUpper v.crosses X) :
    IsUnchanged hQ hR v r r := by
  refine ⟨.id, ?_⟩
  rw [vertexIso_self]
  rfl

/-- The identifications compose. -/
theorem IsUnchanged.symm_trans (h : IsUnchanged hQ hR v r r') (h' : IsUnchanged hQ hR v r r'') :
    IsUnchanged hQ hR v r' r'' := by
  have e : vertexIso hQ hR { v with surface := Y, path := r' }
        { v with surface := Z, path := r'' } =
      (vertexIso hQ hR { v with surface := X, path := r }
        { v with surface := Y, path := r' }).symm ≪≫
      vertexIso hQ hR { v with surface := X, path := r } { v with surface := X, path := r } ≪≫
      vertexIso hQ hR { v with surface := X, path := r } { v with surface := Z, path := r'' } := by
    rw [vertexIso_trans, ← vertexIso_trans hQ hR { v with surface := X, path := r }
      { v with surface := Y, path := r' } { v with surface := Z, path := r'' },
      Iso.symm_self_id_assoc]
  rw [IsUnchanged, e]
  exact exists_hom_eq_id surjective_id h h' (IsUnchanged.refl r)

/-- The reversed identification. -/
theorem IsUnchanged.symm (h : IsUnchanged hQ hR v r r') : IsUnchanged hQ hR v r' r :=
  h.symm_trans (.refl r)

/-- The identifications compose. -/
theorem IsUnchanged.trans (h : IsUnchanged hQ hR v r r') (h' : IsUnchanged hQ hR v r' r'') :
    IsUnchanged hQ hR v r r'' :=
  h.symm.symm_trans h'

/-- **Paths with the same triangle maps.**  Two paths with the same numbers of discs that avoid the
basepoint, and with one triangle map to paths of a strong pair of families whose identification is
the identity, have the identity as identification. -/
theorem isUnchanged_of_isUpperRule {b : CircleFamily E} (hb : AreEquivalentFamilies (E.w m) b₀ b)
    (h₁ : Q .hat ![v.lower, v.upper, b] {0} {1, 2}) (hs : Q .minus ![v.lower, b] {0} {1})
    (h : AreFamilies E ![v.lower, v.upper, b]) {Δ : MultiAnalyticData h.multi}
    {hb' : IsDiagramFamily E b} {hx : CurveFamily.Crosses v.lower b}
    {q : CirclePath S v.isLower hb' hx X} {q' : CirclePath S v.isLower hb' hx Y} {φ : _}
    (e : ∀ x y, markedCount (D := withCircles v.isLower v.isUpper v.crosses) m
      {x | x.1 ∈ S v.lower v.upper} X r.2.1 x y 0 = markedCount
        (D := withCircles v.isLower v.isUpper v.crosses) m {x | x.1 ∈ S v.lower v.upper} Y r'.2.1 x
          y 0)
    (hr : (markedData (D := withCircles v.isLower v.isUpper v.crosses) X
      (Δ.pairData 0 1 (by decide))).IsPath r.2.1)
    (hr' : (markedData (D := withCircles v.isLower v.isUpper v.crosses) Y
      (Δ.pairData 0 1 (by decide))).IsPath r'.2.1)
    (hq : (markedData (D := withCircles v.isLower hb' hx) X
      (Δ.pairData 0 2 (by decide))).IsPath q.2.1)
    (hq' : (markedData (D := withCircles v.isLower hb' hx) Y
      (Δ.pairData 0 2 (by decide))).IsPath q'.2.1)
    (hφ : IsUpperRule (M := h.multi) (i := 0) (j := 1) (l := 2) (by decide) m .hat (h.gens S) X Δ
      r.2.1 q.2.1 φ)
    (hφ' : IsUpperRule (M := h.multi) (i := 0) (j := 1) (l := 2) (by decide) m .hat (h.gens S) Y Δ
      r'.2.1 q'.2.1 φ) {hk hS hord}
    (ht : ∃ hid, (transport (D := withCircles v.isLower hb' hx) m .hat hk hS hord q q').hom =
      VariableComplex.homMk (C := circleComplex m .hat q) (C' := circleComplex m .hat q')
        (LinearMap.id (R := ZMod 2) (M := {x : (withCircles v.isLower hb' hx).Generator |
          x.1 ∈ S v.lower b} × Flavour.hat.levels →₀ ZMod 2)) hid) :
    IsUnchanged hQ hR v r r' := by
  let u : ∀ {Z}, CirclePath S v.isLower hb' hx Z → CircleVertex m .hat S Q a₀ b₀ := fun {Z} q =>
    ⟨v.lower, b, v.isLower, hb', hx, v.related_lower, hb, hQ.of_minus hs, Z, q⟩
  have e₁ := (isEdgeRelation_vertexIso hQ hR).upper { v with surface := X, path := r } q
    (hQ.isSided h₁) h₁ (hc₀ := hb) (hs := hQ.of_minus hs)
  have e₂ := (isEdgeRelation_vertexIso hQ hR).upper { v with surface := Y, path := r' } q'
    (hQ.isSided h₁) h₁ (hc₀ := hb) (hs := hQ.of_minus hs)
  have e₃ := (isEdgeRelation_vertexIso hQ hR).transport (u q) q' hs (hk := hk) (hS := hS)
    (hord := hord)
  refine exists_hom_eq_id_of_comp ((vertexIso_trans hQ hR { v with surface := X, path := r }
    { v with surface := Y, path := r' } (u q')).trans (vertexIso_trans hQ hR
      { v with surface := X, path := r } (u q) (u q')).symm) (FlavourLevels.levelMap_hat_congr e)
    (φ := φ) ?_ ?_ ?_
  · exact (upperHom_eq_homMk h (i := 0) (j := 1) (l := 2) (hQ.isSided h₁) (by decide)
      (by decide) (by decide) (r := r) (q := q) hr hq hφ).imp fun _ g => e₁.trans g
  · exact (upperHom_eq_homMk h (i := 0) (j := 1) (l := 2) (hQ.isSided h₁) (by decide)
      (by decide) (by decide) (r := r') (q := q') hr' hq' hφ').imp fun _ g => e₂.trans g
  · exact ht.imp fun _ g => e₃.trans g

end RefinedNotions.OpenBookClass
