import Canon.Lemmas.Teichmuller.Penner.MappingClassAction
import Canon.Lemmas.Teichmuller.Penner.WPFlipForm
import Canon.Teichmuller.TwistCoordinate.DecoratedForm

/-!
# Lambda lengths and the two-form of an ideal triangulation

Some proofs use a lambda length and a two-form of their own on decorated Teichmüller space. The
lambda length is the official one. The two-form is taken on logarithmic variations of the
coordinates, and its sides are listed counterclockwise, so it is the negative of the official one.

## Main results

* `Published3.Links.lambdaValue_eq_lambdaLength`
* `Published3.Links.triangleTwoForm_eq_neg_sideForm`
-/

namespace Published3.Links

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

/-- The two lambda lengths of an arc at a decorated point are equal. -/
theorem lambdaValue_eq_lambdaLength (x : Teichmuller.DecoratedSpace ι) (A : Set S) :
    x.lambdaValue A = x.lambdaLength A :=
  rfl

/-- The official two-form of an ideal triangulation is the negative of the two-form of its
counterclockwise sides, taken on the logarithmic variations of the coordinates. -/
theorem triangleTwoForm_eq_neg_sideForm {F E : Type*} [Fintype F]
    (T : Surface.IdealTriangulation S F E) (y v w : E → ℝ) :
    Teichmuller.triangleTwoForm T y v w =
      -Teichmuller.Penner.sideForm T.side (fun e => v e / y e) fun e => w e / y e := by
  rw [Teichmuller.triangleTwoForm, Teichmuller.Penner.sideForm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fin.sum_univ_three]
  simp only [Teichmuller.dlogWedge, zero_add, show (1 + 1 : Fin 3) = 2 from rfl,
    show (2 + 1 : Fin 3) = 0 from rfl]
  ring

end Published3.Links
