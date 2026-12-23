import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Proofs.BunExtensions
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.VersalPoints

/-!
# Versal points and framed points over fields

## Main results

* `SatakeTheory.HeckeSlices.FramedPoint.exists_isVersal_hom`: framed points over algebraically closed
  fields come from versal points.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands.CurveBridge
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData DerivedGeometry
open SatakeTheory.OneLabel SatakeTheory.CoarseFunctor

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {V : X.left.Opens} {s : Γ(X.left, V)}
  {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}

omit [IsAlgClosed k] [CharZero k] in
/-- A smooth map from a point over an algebraically closed field has a retraction. -/
theorem exists_retraction_of_smooth {P : ClassicalPrestack k} {b w : P.obj}
    (hb : IsField (P.p.obj b)) (hb' : letI := hb.toField; IsAlgClosed (P.p.obj b)) {m : b ⟶ w}
    [Nontrivial (P.p.obj w)] (hm : (P.p.map m).hom.toRingHom.Smooth) :
    ∃ r : w ⟶ b, m ≫ r = 𝟙 b := by
  let := hb.toField
  obtain ⟨r, hr⟩ := exists_retraction (C := P.p.obj w) (F := P.p.obj b) (f := P.p.map m) hm
  obtain ⟨g, -, hg⟩ := P.exists_factor m (𝟙 _) r ((P.p.map_id _).trans hr.symm)
  exact ⟨g, hg⟩

/-- **Versal points reach the framed points over algebraically closed fields.** -/
theorem FramedPoint.exists_isVersal_hom [ConnectedSpace (PrimeSpectrum H)]
    (hG : IsReductive k (A := H)) (N : ℕ) (t : FramedPoint hV hs (squareRootGerbeProj L))
    (ht : IsField ((squareRootGerbe L).p.obj t.point))
    (ht' : letI := ht.toField; IsAlgClosed ((squareRootGerbe L).p.obj t.point)) :
    ∃ c : FramedPoint hV hs (squareRootGerbeProj L), c.IsVersal N ∧
      Algebra.Smooth k ((squareRootGerbe L).p.obj c.point) ∧ Nonempty (c.Hom N t) := by
  have : Nontrivial ((squareRootGerbe L).p.obj t.point) := ht.nontrivial
  obtain ⟨I, a₀, hsm, hlift, hreach⟩ := exists_smooth_gerbeCharts hG X L
  obtain ⟨i, w₀, m₀, ⟨n₀⟩, hm₀, p₀, -⟩ := hreach t.point (Classical.arbitrary _)
  have : Nontrivial ((squareRootGerbe L).p.obj w₀) := p₀.nontrivial
  obtain ⟨r₀, -⟩ := exists_retraction_of_smooth ht ht' hm₀
  obtain ⟨a, ha, hsa, har⟩ := exists_isVersal_zero hV hs (hlift i) (hsm i)
  obtain ⟨w, l, n, hl, hls, hln⟩ := har (n₀ ≫ r₀) t.position t.le_preimage
  obtain ⟨p₁, -⟩ := hls (Classical.arbitrary _)
  have : Nontrivial ((squareRootGerbe L).p.obj w) := p₁.nontrivial
  obtain ⟨r, hr⟩ := exists_retraction_of_smooth ht ht' hl
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  obtain ⟨c, n', r', hc, hcN, hnr, hn', hcp⟩ := a.exists_jets N
  obtain ⟨f, -⟩ := hcN (t := t) ⟨n ≫ r, by
    refine (comp_position n r a.position).trans ((congrArg
      (algHomEquivSpec r.point.map.hom ≫ ·) hln.symm).trans ?_)
    refine (comp_position l r t.position).symm.trans ?_
    rw [hr]
    exact (congrArg (· ≫ t.position) algHomEquivSpec_id).trans (Category.id_comp _),
    jetι_zero_comp _ _⟩
  exact ⟨c, hc ha, smooth_of_hom _ hn' hsa, ⟨f⟩⟩

end SatakeTheory.HeckeSlices

end
