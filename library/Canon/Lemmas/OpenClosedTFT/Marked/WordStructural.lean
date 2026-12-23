/-
The data of the structural morphisms between words.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.DatumCylinder
import Canon.Lemmas.OpenClosedTFT.Marked.WordTensor

/-!
# The data of the structural morphisms between words

A morphism which is the class of a diffeomorphism carrying pieces to pieces has the datum of a
reindexed cylinder; this covers identities, identifications of equal words and braidings.

## Main results

* `OpenClosedWord.hasData_of_carries`: classes of diffeomorphisms.
* `OpenClosedWord.hasData_id`, `OpenClosedWord.hasData_eqToHom`, `OpenClosedWord.hasData_braiding`.
-/

open CategoryTheory MonoidalCategory OpenClosedTFT
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedWord

/-- **The datum of a diffeomorphism** which carries pieces to pieces is that of the reindexed
cylinder. -/
theorem hasData_of_carries {v w : OpenClosedWord} {f : v ⟶ w}
    {φ : v.toCurve.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ w.toCurve.carrier}
    {hφ : v.toCurve.orientation.Preserves w.toCurve.orientation φ}
    {σ : Circles v.seq ≃ Circles w.seq} {τ : Intervals v.seq ≃ Intervals w.seq}
    (hf : forget.map f = OpenClosedBordism.Hom.ofDiffeo φ hφ)
    (hc : (CurvePieces.ofSeq v.seq).Carries (CurvePieces.ofSeq w.seq) φ σ τ) :
    HasData f (SurfaceDatum.cylinderDatum σ τ) := by
  refine ⟨(OpenClosedBordism.cylinder v.toCurve).relabelOut φ hφ, hf, ?_⟩
  refine ((MarkedSurface.hasDatum_cylinder (CurvePieces.ofSeq v.seq)).relabelOut hφ
    hc.reverse).of_iso ?_
  exact
    { compEquiv := Equiv.refl _
      circ_eq := fun c => by rcases c with c | c <;> rfl
      intv_eq := fun a => by rcases a with a | a <;> rfl
      succ_eq := Equiv.ext fun a => by
        rcases a with a | a <;>
          simp [SurfaceDatum.relabel, SurfaceDatum.cylinderDatum, Equiv.permCongr_apply]
      windows_eq := fun _ => rfl
      genus_eq := fun _ => rfl }

/-- The datum of an identity is that of the cylinder. -/
theorem hasData_id (v : OpenClosedWord) :
    HasData (𝟙 v) (SurfaceDatum.cylinderDatum (Equiv.refl _) (Equiv.refl _)) :=
  hasData_of_carries
    ((forget.map_id v).trans (OpenClosedBordism.Hom.ofDiffeo_refl v.toCurve).symm)
    (CurvePieces.Carries.refl _)

/-- The datum of an identification of equal words. -/
theorem hasData_eqToHom {v w : OpenClosedWord} (h : v = w) :
    HasData (eqToHom h) (SurfaceDatum.cylinderDatum (Circles.cast (congrArg seq h))
      (Intervals.cast (congrArg seq h))) := by
  subst h
  exact hasData_id v

/-- The datum of a braiding. -/
theorem hasData_braiding (v w : OpenClosedWord) :
    HasData (β_ v w).hom (SurfaceDatum.cylinderDatum
      ((Circles.append v.seq w.seq).trans ((Equiv.sumComm _ _).trans
        (Circles.append w.seq v.seq).symm))
      ((Intervals.append v.seq w.seq).trans ((Equiv.sumComm _ _).trans
        (Intervals.append w.seq v.seq).symm))) := by
  obtain ⟨φ, hφ, he, hc⟩ := exists_braiding_eq v w
  exact hasData_of_carries he hc

end OpenClosedWord
