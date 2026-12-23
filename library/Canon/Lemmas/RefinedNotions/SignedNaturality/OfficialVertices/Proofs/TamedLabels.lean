/-
Systems of orientations of a pointed diagram, compared with the absolute one.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.DiagramSystems
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.RatioTwist
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteRule
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.LoopTwists

/-!
# Labels of systems of orientations

Up to signs of the generators every system of orientations of the discs of a diagram with one
basepoint is the absolute one, twisted by a map of the surface to the circle.

## Main definitions

* `RefinedNotions.SignedNaturality.IsTwistedBy`: the system is the absolute one, twisted by a map.

## Main results

* `RefinedNotions.SignedNaturality.exists_isTwistedBy`: there is such a map.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open Bruschlinsky FarFloer.Signs
open FloerAnalysis.Degeneration (Gen Cls)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram}

variable (D) in
/-- The absolute orientations of the discs of a diagram. -/
def absoluteOrientation : TamedOrientations D :=
  discOrientation ⟨D.isCurveFamily_lower, D.contMDiff_lower⟩ ⟨D.isCurveFamily_upper,
    D.contMDiff_upper⟩ D.crosses

/-- Between the generators in `G` and up to their signs `ε` the system `õ` is the absolute one,
twisted by the map `W` to the circle. -/
def IsTwistedBy (õ : TamedOrientations D) (G : Set D.Generator) (W : C(D.Surface, Circle))
    (ε : D.Generator → ℤˣ) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ φ : Cls D.lower D.upper x y, HasSignRatio (absoluteOrientation D) õ φ
    (ε x * ε y * (classTwist W {D.lower}).disc φ)

/-- The families of a diagram are different. -/
theorem upper_notMem (D : PointedDiagram) :
    D.upper ∉ ({D.lower} : Set (Fin D.d → Circle → D.Surface)) := fun h => by
  have h0 := D.crosses ⟨0, D.d_pos⟩ ⟨0, D.d_pos⟩ 1 1 (congrFun (congrFun h.symm _) _)
  rw [congrFun (mem_singleton_iff.1 h) _, ← Complex.normSq_eq_conj_mul_self] at h0
  exact h0 (Complex.ofReal_im _)

/-- **Every system of orientations** is the absolute one, twisted by a map to the circle, up to
signs of the generators. -/
theorem exists_isTwistedBy (hk : D.k = 1) (õ : TamedOrientations D) {G : Set D.Generator}
    (hG : ∀ x ∈ G, ∀ y ∈ G, Nonempty (Cls D.lower D.upper x y)) :
    ∃ W ε, IsTwistedBy õ G W ε := by
  have := D.isOfType.compactSpace
  have hS : _root_.Surface.IsOfType D.Surface D.d 0 0 := by
    have := D.d_add_one
    exact (by omega : D.genus = D.d) ▸ D.isOfType
  obtain ⟨χ, hχ, hmul, hconst⟩ := SignedStages.exists_tamedRatioCharacter (absoluteOrientation D) õ
  have m : Fin D.k := ⟨0, by omega⟩
  obtain ⟨W, ε, h⟩ := exists_disc_eq_classTwist (χ := fun {x y} φ => χ (x := x) (y := y) φ)
    (fun φ ψ => hmul φ ψ) (fun {x} φ {f k} hf h => (hconst _ φ 0 f k (isDomain_refl x.2) hf
      fun q hq => by simp [h q hq]).trans (sign_refl_eq_one (fun φ ψ => hmul φ ψ) x)) hS
    (FloerTheory.AbsoluteGrading.isAttachingFamily_of_isDiagramFamily hk
      (FloerAnalysis.Isotopy.isDiagramFamily_lower D) m)
    (FloerTheory.AbsoluteGrading.isAttachingFamily_of_isDiagramFamily hk
      (FloerAnalysis.Isotopy.isDiagramFamily_upper D) m) D.crosses hG
  exact ⟨W, ε, fun x hx y hy φ => h {D.lower} rfl (upper_notMem D) x hx y hy φ ▸ hχ x y φ⟩

variable {õ : TamedOrientations D} {G : Set D.Generator} {W W' : C(D.Surface, Circle)}
  {ε ε' : D.Generator → ℤˣ}

end RefinedNotions.SignedNaturality
