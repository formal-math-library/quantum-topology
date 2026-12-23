/-
The forms of a joined graph over configurations in both pieces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossingIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.FrontTerms
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedData
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedSlots

/-!
# The forms of a joined graph

Over configurations in both pieces off the seam, the factors of a joined graph for the forms made
from those of the pieces are the factors of the pieces away from the seam and, at each crossing,
the fibre integral over a seam point of the two factors meeting there.

## Main definitions

* `QuantisationTheory.BVBFV.IsGluedSplit`: monomials and variables of the glued manifold restrict
  to those of the pieces.
* `QuantisationTheory.BVBFV.IsGluedTangent`: vectors at configurations in both pieces, glued.
* `QuantisationTheory.BVBFV.pieceHom`, `QuantisationTheory.BVBFV.crossForms`: the forms of the pieces.
* `QuantisationTheory.BVBFV.crossedHom`: the forms of the joined graph.

This file contains lemmas and auxiliary definitions only.
-/

open Function Set
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (Gl : BoundaryGluing P₁ P₂ P)
  {G₁ : GaugeData n P₁.M P₁.N} {G₂ : GaugeData n P₂.M P₂.N} {G : GaugeData n P.M P.N}
  {ι : Type} {V : Interaction n P.M ι} {V₁ : Interaction n P₁.M ι} {V₂ : Interaction n P₂.M ι}
  {K K₁ K₂ : ℕ} {side : G.Res → Bool} {τ : Fin K → V.Monomial}
  {l : List (G.variables ι).Point} {τ₁ : Fin K₁ → V₁.Monomial} {a : List (G₁.variables ι).Point}
  {τ₂ : Fin K₂ → V₂.Monomial} {c : List (G₂.variables ι).Point} {k : ℕ}
  (S : PartSplit side τ l τ₁ a τ₂ c)
  (D : SeamPairings (endField (V := V₁) (τ := τ₁) (l := a))
    (endField (V := V₂) (τ := τ₂) (l := c)) endOk endOk k)

/-- The monomials and fields of the glued manifold restrict to those of the pieces. -/
structure IsGluedSplit : Prop where
  /-- The coefficients on the first piece. -/
  coeff_fst : ∀ (v : Fin K₁) (x : P₁.M), x ∉ range (seamPointFst Gl) →
    (⟨V.coeffDegree (τ (S.bulk (Sum.inl v))),
        (show PointVector n [⋀^Fin (V.coeffDegree (τ (S.bulk (Sum.inl v))))]→L[ℝ] ℝ from
          V.coeff (τ (S.bulk (Sum.inl v))) (Gl.fold (Sum.inl x))).compContinuousLinearMap
            (foldTangentFst Gl x)⟩ : HomForm (PointVector n)) =
      ⟨V₁.coeffDegree (τ₁ v), V₁.coeff (τ₁ v) x⟩
  /-- The coefficients on the second piece. -/
  coeff_snd : ∀ (v : Fin K₂) (x : P₂.M), x ∉ range (seamPointSnd Gl) →
    (⟨V.coeffDegree (τ (S.bulk (Sum.inr v))),
        (show PointVector n [⋀^Fin (V.coeffDegree (τ (S.bulk (Sum.inr v))))]→L[ℝ] ℝ from
          V.coeff (τ (S.bulk (Sum.inr v))) (Gl.fold (Sum.inr x))).compContinuousLinearMap
            (foldTangentSnd Gl x)⟩ : HomForm (PointVector n)) =
      ⟨V₂.coeffDegree (τ₂ v), V₂.coeff (τ₂ v) x⟩
  /-- The fields on the boundary of the first piece. -/
  field_fst : ∀ (b : Fin (boundaryCount G₁ a)) (z : P.N) (y : P₁.N), Gl.outer z = Sum.inl y →
    (boundaryForm (G := G) ((boundaryPositions G l).get (S.boundary (Sum.inl b))) z :
        HomForm (SeamVector n)) =
      (boundaryForm (G := G₁) ((boundaryPositions G₁ a).get b) y).comp
        (mfderiv (𝓡 n) (𝓡 n) Gl.outer z)
  /-- The fields on the boundary of the second piece. -/
  field_snd : ∀ (b : Fin (boundaryCount G₂ c)) (z : P.N) (y : P₂.N), Gl.outer z = Sum.inr y →
    (boundaryForm (G := G) ((boundaryPositions G l).get (S.boundary (Sum.inr b))) z :
        HomForm (SeamVector n)) =
      (boundaryForm (G := G₂) ((boundaryPositions G₂ c).get b) y).comp
        (mfderiv (𝓡 n) (𝓡 n) Gl.outer z)
  /-- The residual variables of the first piece keep their values. -/
  residual_fst : ∀ (j : Fin a.length) (inA : Bool) (i : ι) (r : G₁.Res) (v : ℝ),
    a.get j = ⟨Sum.inl (inA, i, r), v⟩ → l.get (S.posFst j) = ⟨Sum.inl (inA, i, S.resFst r), v⟩
  /-- The residual variables of the second piece keep their values. -/
  residual_snd : ∀ (j : Fin c.length) (inA : Bool) (i : ι) (r : G₂.Res) (v : ℝ),
    c.get j = ⟨Sum.inl (inA, i, r), v⟩ → l.get (S.posSnd j) = ⟨Sum.inl (inA, i, S.resSnd r), v⟩

/-- **A map of vectors at configurations in both pieces** to those at the configuration they make
in the glued manifold, with boundary points `z`. -/
structure IsGluedTangent (x₁ : Fin K₁ → P₁.M) (x₂ : Fin K₂ → P₂.M)
    (z : Fin (boundaryCount G l) → P.N)
    (T : ConfigurationVector n K₁ (boundaryCount G₁ a) × ConfigurationVector n K₂ (boundaryCount G₂ c)
      →L[ℝ] ConfigurationVector n K (boundaryCount G l)) : Prop where
  /-- At a bulk point of the first piece. -/
  bulk_fst : ∀ u j, (T u).1 (S.bulk (Sum.inl j)) = foldTangentFst Gl (x₁ j) (u.1.1 j)
  /-- At a bulk point of the second piece. -/
  bulk_snd : ∀ u j, (T u).1 (S.bulk (Sum.inr j)) = foldTangentSnd Gl (x₂ j) (u.2.1 j)
  /-- At a boundary point of the first piece. -/
  boundary_fst : ∀ u b, (mfderiv (𝓡 n) (𝓡 n) Gl.outer (z (S.boundary (Sum.inl b)))
    ((T u).2 (S.boundary (Sum.inl b))) : SeamVector n) = u.1.2 b
  /-- At a boundary point of the second piece. -/
  boundary_snd : ∀ u b, (mfderiv (𝓡 n) (𝓡 n) Gl.outer (z (S.boundary (Sum.inr b)))
    ((T u).2 (S.boundary (Sum.inr b))) : SeamVector n) = u.2.2 b

/-- The constant form of degree zero. -/
def unitForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : HomForm E :=
  ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1⟩

/-- The forms of the joined graph: the parameters in pairs have none. -/
def crossedHom (x : Fin K → P.M) (z : Fin (boundaryCount G l) → P.N) :
    GraphSlot V G τ l ⊕ Fin l.length → HomForm (ConfigurationVector n K (boundaryCount G l)) :=
  Sum.elim (slotHom (pairingGraph (joinedPairing S D)) x z) fun _ => unitForm _

variable (x₁ : Fin K₁ → P₁.M) (y₁ : Fin (boundaryCount G₁ a) → P₁.N) (x₂ : Fin K₂ → P₂.M)
  (y₂ : Fin (boundaryCount G₂ c) → P₂.N)

/-- The vectors at configurations of both pieces and at tuples of seam points. -/
abbrev JoinedVector (n K₁ m₁ K₂ m₂ k : ℕ) : Type :=
  (ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂) × PowerVector n k

/-- The forms of both pieces with the fields at the seam points `s`, in all coordinates. -/
def pieceHom (s : Fin k → Gl.S) : JoinedItem D →
    HomForm (JoinedVector n K₁ (boundaryCount G₁ a) K₂ (boundaryCount G₂ c) k) :=
  Sum.elim
    (fun z => ((slotHom (graphFst D) x₁ (Fin.append (Gl.seam₁ ∘ s) y₁ ∘
        Fin.cast (boundaryCount_frontList false D.1.1 a (fun _ => 0) 0)) z).comp
      (configurationCast n K₁ (boundaryCount_frontList false D.1.1 a (fun _ => 0) 0).symm)).comp
        (bigFst Gl s))
    fun z => ((slotHom (graphSnd D) x₂ (Fin.append (Gl.seam₂ ∘ s) y₂ ∘
        Fin.cast (boundaryCount_frontList true D.1.1 c (fun _ => 0) 0)) z).comp
      (configurationCast n K₂ (boundaryCount_frontList true D.1.1 c (fun _ => 0) 0).symm)).comp
        (bigSnd Gl s)

/-- The forms at the seam point `s` of the crossing `r`, that of the second piece first. -/
def crossForms (r : Fin k) (s : Gl.S) :
    List (HomForm ((ConfigurationVector n K₁ (boundaryCount G₁ a) ×
      ConfigurationVector n K₂ (boundaryCount G₂ c)) × SeamVector n)) :=
  let fstVector := (ContinuousLinearMap.fst ℝ (ConfigurationVector n K₁ (boundaryCount G₁ a))
    (ConfigurationVector n K₂ (boundaryCount G₂ c))).comp
      (ContinuousLinearMap.fst ℝ _ (SeamVector n))
  let sndVector := (ContinuousLinearMap.snd ℝ (ConfigurationVector n K₁ (boundaryCount G₁ a))
    (ConfigurationVector n K₂ (boundaryCount G₂ c))).comp
      (ContinuousLinearMap.fst ℝ _ (SeamVector n))
  let inner := ContinuousLinearMap.snd ℝ (ConfigurationVector n K₁ (boundaryCount G₁ a) ×
    ConfigurationVector n K₂ (boundaryCount G₂ c)) (SeamVector n)
  [(match D.end₂ r with
    | Sum.inl h => propagatorAt G₂.eta (h.point x₂ y₂, seamPointSnd Gl s)
        ((h.pointDeriv y₂).comp sndVector) ((seamTangentSnd Gl s).comp inner)
    | Sum.inr j => (residualForm (G := G₂) j.1 (seamPointSnd Gl s)).comp
        ((seamTangentSnd Gl s).comp inner)),
    match D.end₁ r with
    | Sum.inl g => propagatorAt G₁.eta (seamPointFst Gl s, g.point x₁ y₁)
        ((seamTangentFst Gl s).comp inner) ((g.pointDeriv y₁).comp fstVector)
    | Sum.inr j => (residualForm (G := G₁) j.1 (seamPointFst Gl s)).comp
        ((seamTangentFst Gl s).comp inner)]

/-- The form degree of what replaces a crossing. -/
def crossDegree (r : Fin k) : ℕ :=
  match D.end₂ r, D.end₁ r with
  | Sum.inl _, Sum.inl _ => n
  | Sum.inl _, Sum.inr j => variableFormDegree G₁ (a.get j.1).1
  | Sum.inr j, Sum.inl _ => variableFormDegree G₂ (c.get j.1).1
  | Sum.inr _, Sum.inr _ => 0

/-- The sign of a representative of the first piece carried to the second. -/
def crossSign (r : Fin k) : ℝ :=
  match D.end₂ r, D.end₁ r with
  | Sum.inl _, Sum.inr j => (-1) ^ (n * (variableFormDegree G₁ (a.get j.1).1 + 1))
  | _, _ => 1

/-- The value of two representatives paired along the seam, one elsewhere. -/
def crossValue (r : Fin k) : ℝ :=
  match D.end₂ r, D.end₁ r with
  | Sum.inr j, Sum.inr j' =>
      seamFibre Gl.seamOrientation 0 (fun s =>
        [((residualForm (G := G₂) j.1 (seamPointSnd Gl s)).comp
          ((seamTangentSnd Gl s).comp (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)))),
        (residualForm (G := G₁) j'.1 (seamPointFst Gl s)).comp
          ((seamTangentFst Gl s).comp (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)))])
        Fin.elim0
  | _, _ => 1

end QuantisationTheory.BVBFV
