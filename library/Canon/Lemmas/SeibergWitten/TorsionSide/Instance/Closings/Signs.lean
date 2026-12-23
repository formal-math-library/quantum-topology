/-
The signs of closings as closing signs of the geometric system.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Closings
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Base
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Matching

/-!
# The meridional closings of closed braids

With the signs of fillings taken from those of closings, closings with their signs obey the rules
of the closing signs.  The exterior of a closure is closed by the solid tori of its tube, the
meridional closing; with a centre this decorates it.

## Main definitions

* `SeibergWitten.TorsionSide.Comparison.closingSigns`: closings with their signs.
* `SeibergWitten.TorsionSide.TorusManifold.Closing.ofTube`: the meridional closing.
* `SeibergWitten.TorsionSide.BraidClosure.meridionalDecoration`: the decorated exteriors.

## Main results

* `SeibergWitten.TorsionSide.BraidClosure.IsSphereMatching.closedParity_capField_eq`: meridional
  closings of matched exteriors have one parity.
-/

open scoped Manifold ContDiff
open Knot Braid

noncomputable section

namespace SeibergWitten.TorsionSide

variable (glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop)

/-- **Closings with their signs.**  A filling with a sign carries them. -/
def Comparison.closingSigns :
    ClosingSigns (geometricSystem
      (Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign)) where
  Closing P := P.manifold.Closing
  sign κ := κ.sign
  comp f κ := κ.comp f.filling f.isComparison.2.isLinear
  sign_comp f κ := f.isComparison.2.sign_comp κ
  IsTwist κ κ' := κ.sign = κ'.sign
  sign_eq_of_isTwist h := h

section Tube

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  {n : ℕ} {L : Link (𝓡 3) M n}

/-- **The meridional closing** of the complement of a link, by the solid tori of its tube. -/
def TorusManifold.Closing.ofTube (T : Tube L) (o : Manifold.Orientation (𝓡 3) M) :
    (linkPiece T o).Closing where
  space := closedPiece o
  numEnds_eq := rfl
  tubes := TorusTubes.ofTube T o
  incl := (Drilling.linkPiece T o).incl
  isOpenEmbedding_incl := (Drilling.linkPiece T o).isOpenEmbedding_incl
  isLocalDiffeomorph_incl := (Drilling.linkPiece T o).isLocalDiffeomorph_incl
  preserves_incl := (Drilling.linkPiece T o).preserves_incl
  range_incl := (Drilling.linkPiece T o).range_incl
  coord _ := Diffeomorph.refl _ _ _
  coord_mul _ _ _ := rfl
  incl_torusEnd i p := (Drilling.linkPiece T o).incl_torusEnd (Sum.inl i) p

end Tube

/-- **Meridional closings of matched exteriors have one parity**, when parities are natural and
constant along segments of fields without zeros. -/
theorem BraidClosure.IsSphereMatching.closedParity_capField_eq {d d' : Σ x, BraidClosure x}
    {F : EndMatching (BraidClosure.exterior d) (BraidClosure.exterior d')}
    (hF : BraidClosure.IsSphereMatching F)
    (hnat : ∀ {Y Y' : TorusManifold} (Ψ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.carrier),
      Y.orientation.Preserves Y'.orientation Ψ → ∀ X : Y.Field,
        Y'.closedParity (TorusManifold.pushField Ψ X) = Y.closedParity X)
    (hseg : ∀ {Y : TorusManifold} (X X' : Y.Field),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) →
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 3) Y.carrier)) →
      (∀ (s : ℝ) x, (1 - s) • X x + s • X' x ≠ 0) → Y.closedParity X = Y.closedParity X')
    (Q : (BraidClosure.exterior d).OutwardField) :
    let κ := TorusManifold.Closing.ofTube d.2.tube (Manifold.sphereOrientation 3)
    let κ' := TorusManifold.Closing.ofTube d'.2.tube (Manifold.sphereOrientation 3)
    κ'.space.closedParity (κ'.capField (Q.map F)) = κ.space.closedParity (κ.capField Q) := by
  obtain ⟨Φ, hΦo, hincl, hcore⟩ := hF.exists_sphere
  refine F.closedParity_capField_eq (Φ := Φ) (fun x => (hincl x).symm) (fun i a => ?_)
    hnat hseg hΦo Q
  show Φ (d.2.tube (F.ends i) (Complex.arg (a : ℂ), 0)) =
    d'.2.tube i (Complex.arg (a : ℂ), 0)
  exact ((congrArg Φ (d.2.tube.core _ _)).trans (hcore i _)).trans (d'.2.tube.core _ _).symm

/-- **The decorated exteriors of closed braids**: a centre and the meridional closing. -/
def BraidClosure.meridionalDecoration
    (hcentre : ∀ E : TorusManifold, ConnectedSpace E.carrier → ∃ m : E.H, E.IsCentre m) :
    BraidClosure.Decoration (Comparison.closingSigns glueSign) :=
  have hconn : ∀ d : Σ x, BraidClosure x, ConnectedSpace (BraidClosure.exterior d).carrier :=
    fun d =>
      have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
        isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
          (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
              exact_mod_cast Nat.one_lt_ofNat) _ zero_le_one)
      have := pathConnectedSpace_linkPiece d.2.tube (Manifold.sphereOrientation 3)
      inferInstance
  { base := fun d => ⟨(hcentre _ (hconn d)).choose, hconn d, (hcentre _ (hconn d)).choose_spec⟩
    closing := fun d => TorusManifold.Closing.ofTube d.2.tube (Manifold.sphereOrientation 3) }

end SeibergWitten.TorsionSide

end
