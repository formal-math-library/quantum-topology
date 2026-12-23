import Canon.Lemmas.Supergeometry.Line.FermionBases
import Canon.Lemmas.Supergeometry.Line.TwistAlgebra

/-!
# Moving frames at the ends of a bordism

## Main results

* `Supermanifold.LineBordism.MovingFrame.piece_ne_neg_of_end`: the double cover of a component that
  has an end is trivial.
* `Supermanifold.LineBordism.Over.exists_incoming`,
  `Supermanifold.LineBordism.Over.exists_outgoing`: the moving frames of the ends of a bordism, as
  frames of the bordism.
-/

open TopologicalSpace Set Topology FurtherTheory

noncomputable section

namespace Supermanifold.LineBordism

open LineFamily

variable {S : Supermanifold.{0}} {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁} {k : ℕ} {n : ℤ}
  {U : Opens S.space}

theorem mk_spinEnd_ne_neg {s : S.space} (a : SpinEnds Y₀ Y₁ s) :
    (ConnectedComponents.mk (B.spinEnd a) : B.family.SpinComponents B.core s) ≠
      -ConnectedComponents.mk (B.spinEnd a) := by
  intro h
  obtain ⟨a', e, h'⟩ := B.exists_spinEnd_eq (b := ⟨-(B.spinEnd a).1, (B.spinEnd a).2⟩)
    (B.point_spinEnd a)
  rcases (B.exists_other_spinEnd a).1 a' ((congrArg ConnectedComponents.mk h').trans h.symm) with
    rfl | e'
  · exact Spin.neg_ne_self _ (congrArg Subtype.val h').symm
  · exact neg_units_ne_self _ (e ▸ e').symm

namespace MovingFrame

/-- The component of a frame at one of the ends is not the one on the other sheet. -/
theorem piece_ne_neg_of_end {p : B.MovingFrame n.natAbs U} {s : U} {a : SpinEnds Y₀ Y₁ s.1}
    (h : (B.spinEnd a).1 = (p.2.1 s).toSpin) : p.piece s ≠ -p.piece s := by
  intro e
  have e' : p.component s = -p.component s := eq_of_heq (Sigma.mk.inj e).2
  have h' : B.spinEnd a = ⟨(p.2.1 s).toSpin, Frame.proj_toSpin (p.2.2 s)⟩ := Subtype.ext h
  exact B.mk_spinEnd_ne_neg a (h' ▸ e')

theorem isImage_self {φ : Germ B.core B.core} (e : φ = .id _) (p : B.MovingFrame k U) :
    IsImage (.id S) φ p p := by
  refine ⟨rfl, fun s t h => ?_⟩
  obtain rfl : s = t := Subtype.ext h
  exact e ▸ Frame.isImage_id_iff.2 rfl

end MovingFrame

namespace Over

open MovingFrame

variable {A₀ A₁ : LineObject.ToPoint S} (B : LineBordism.Over A₀ A₁)

/-- A moving frame of the incoming object, as one of the bordism. -/
theorem exists_incoming (p : (refl A₀).MovingFrame n.natAbs U) (s : U) :
    ∃ (N : Opens S.space) (hN : N ≤ U) (q : B.MovingFrame n.natAbs N), s.1 ∈ N ∧
      IsImage (.id S) (Gluing.reflLeft B).first (p.restrict hN) q ∧
        ∀ t, q.piece t ≠ -q.piece t := by
  have h := isIsometricGerm_ofSubset (Y := A₀.1.toLineFamily) (core_refl A₀.1).subset
  have hi := (Gluing.reflLeft B).isGluing.1.1
  obtain ⟨N, hN, q, hs, hq⟩ := exists_image hi p s
  refine ⟨N, hN, q, hs, hq, fun t => piece_ne_neg_of_end
    (a := .inl ⟨Spin.map h (p.2.1 (Set.inclusion hN t)).toSpin, Frame.proj_toSpin (p.2.2 _)⟩) ?_⟩
  exact (Spin.map_map B.isIsometric_incoming h _).trans (((isImage_iff hi).1 hq).2 t t rfl)

/-- A moving frame of the outgoing object, as one of the bordism. -/
theorem exists_outgoing (p : (refl A₁).MovingFrame n.natAbs U) (s : U) :
    ∃ (N : Opens S.space) (hN : N ≤ U) (q : B.MovingFrame n.natAbs N), s.1 ∈ N ∧
      IsImage (.id S) (Gluing.reflRight B).second (p.restrict hN) q ∧
        ∀ t, q.piece t ≠ -q.piece t := by
  have h := isIsometricGerm_ofSubset (Y := A₁.1.toLineFamily) (core_refl A₁.1).subset
  have hi := (Gluing.reflRight B).isGluing.1.2
  obtain ⟨N, hN, q, hs, hq⟩ := exists_image hi p s
  refine ⟨N, hN, q, hs, hq, fun t => piece_ne_neg_of_end
    (a := .inr ⟨Spin.map h (p.2.1 (Set.inclusion hN t)).toSpin, Frame.proj_toSpin (p.2.2 _)⟩) ?_⟩
  exact (Spin.map_map B.isIsometric_outgoing h _).trans (((isImage_iff hi).1 hq).2 t t rfl)

end Over

end Supermanifold.LineBordism

end
