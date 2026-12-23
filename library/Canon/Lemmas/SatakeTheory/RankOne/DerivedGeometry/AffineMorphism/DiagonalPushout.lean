import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Affine
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.EdgePushout
import Canon.Lemmas.InfinityCat.PullbackCoproductClasses

/-!
# The diagonal at an affine open is a pushout along the multiplication

Let `q : X ⟶ S` be a left fibration, `ψ : K ⟶ X ×_S X` a trivial fibration, `D : X ⟶ K` a lift
of the diagonal and `ρ : Z ⟶ K` a left fibration replacing `D`.  Let `U ⟶ X` be a monomorphic
left fibration whose total space has a strongly initial vertex over `a`, and let `c` be a
coproduct of `a` with itself.  Then an edge `μ : c ⟶ a` restricts to the identity on both copies
of `a`, and the end of an initial vertex of `ρ` over the slice under the image of the initial
vertex is the corner of a pushout of `μ` along itself.  The edge `μ` lies below an edge out of a
vertex `m` of `K` over the coproduct, which is initial among the pairs of points of `U`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

variable {S K : SSet.{u}}

/-- Homotopic edges have homotopic images. -/
theorem homMk_map_ofEq [Quasicategory S] [Quasicategory K] (F : K ⟶ S) {x y : K _⦋0⦌}
    {e e' : Edge x y} (h : homMk e.toTruncated = homMk e'.toTruncated) {a b : S _⦋0⦌}
    (hx : F.app _ x = a) (hy : F.app _ y = b) :
    homMk ((e.map F).ofEq hx hy).toTruncated = homMk ((e'.map F).ofEq hx hy).toTruncated := by
  subst hx hy
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e (Edge.id y) e').2
    (((congrArg (homMk e.toTruncated ≫ ·)
      (SSet.Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj K) y)).trans
        (Category.comp_id _)).trans h)
  have hid : (Edge.id y).map F = Edge.id (F.app _ y) :=
    SSet.Edge.ext (σ_naturality_apply F 0 y)
  have := (TwoCells.nonempty_compStruct_iff (e.map F) ((Edge.id y).map F) (e'.map F)).1
    ⟨t.map F⟩
  rw [hid] at this
  exact ((Category.comp_id _).symm.trans (congrArg (homMk (e.map F).toTruncated ≫ ·)
    (SSet.Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj S) _).symm)).trans this

end SatakeTheory.RankOne.DerivedGeometry
