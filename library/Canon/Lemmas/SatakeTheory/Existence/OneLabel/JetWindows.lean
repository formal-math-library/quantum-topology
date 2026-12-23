import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DiscJetWindow
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.JetPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Windows

/-!
# Jets and the points of loops over algebras

A map of formal discs and an arc move the point of a loop in the lattice ambient as their jet does.

## Main definitions and results

* `SatakeTheory.OneLabel.loopPointOver`: the point of a loop.
* `SatakeTheory.OneLabel.discMatrix_eq_discJetMatrix`: the matrix of the map and the arc is that of
  the jet.
* `SatakeTheory.OneLabel.discJetPoints_act_loopPointOver`: the action on the points of loops.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement Opposite

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) {R S : CommAlgCat.{u} k} (c : DiscChange R S) (a : ArcGroup k H S)

theorem discMatrix_eq_discJetMatrix (j : Fin ρ.count) :
    discMatrix ρ N c a j = ρ.discJetMatrix N j (c.jet (2 * N) a) := by
  ext p q
  have h := ρ.coeff_jet_act N j c a (y := bandVec R (-N) p) (bandVec_mem (-N) p) q
  have e : (fun p' : ρ.Slots j N => c.base.hom
      ((bandVec (R : Type u) (-N) p p'.down.1).coeff ((p'.down.2.1 : ℤ) - N))) = Pi.single p 1 :=
    funext fun p' => (congrArg c.base.hom (congrFun (band_bandVec (R := R) (-N) p) p')).trans (by
      simp only [Pi.single_apply, apply_ite c.base.hom, map_one, map_zero])
  rw [e, Matrix.single_one_vecMul] at h
  exact h

variable {ρ N} {g : LoopGroup k H R}

/-- The point of a loop in the lattice ambient over `k`. -/
def loopPointOver (hg : HasLevel ρ N g) : (algSpec (.of k)).obj (op R) ⟶ ρ.latticeAmbient N k :=
  Over.homMk (windowPoint hg) (windowPoint_hom hg)

/-- **The jet of a map of discs and an arc moves the point of a loop to that of its image.** -/
theorem discJetPoints_act_loopPointOver (hg : HasLevel ρ N g) (a' : ArcGroup k H S) :
    (ρ.discJetPoints N).act S (c.jet (2 * N) a) ((algSpec (.of k)).map c.base.op ≫
      loopPointOver hg) = loopPointOver (hg.mul_loops_mul c a a') := by
  set x := (algSpec (.of k)).map c.base.op ≫ loopPointOver hg with hx
  refine Over.OverMorphism.ext ?_
  exact windowPoint_mul_loops_mul c a a' hg (K := S) (x := (ρ.constantPoint N x).left) _
    (fun j => (discMatrix_eq_discJetMatrix ρ N c a j).symm)
    ((ρ.constantPoint_hom N x).trans (Spec.map_id _).symm)
    (congrArg Over.Hom.left (ρ.constantPoint_projection N x))

end SatakeTheory.OneLabel

end
