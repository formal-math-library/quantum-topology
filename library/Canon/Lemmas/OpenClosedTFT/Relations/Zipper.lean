/-
The zipper and the cozipper in the category of words.
-/
import Canon.Lemmas.OpenClosedTFT.Relations.Interval
import Canon.Lemmas.OpenClosedTFT.Relations.Circle

/-!
# The relations of the zipper and the cozipper

Both sides of every relation are planar with the same successor; in the Cardy condition the two
intervals lie on the two boundary cycles of an annulus.

## Main results

* `OpenClosedWord.PlanarGenerators.one_ι`, `OpenClosedWord.PlanarGenerators.mul_ι`: the zipper is
  multiplicative.
* `OpenClosedWord.PlanarGenerators.knowledge`, `OpenClosedWord.PlanarGenerators.duality`,
  `OpenClosedWord.PlanarGenerators.cardy`.
-/

open CategoryTheory MonoidalCategory OpenClosedTFT OpenClosedTFT.SurfaceDatum Equiv

attribute [local instance] Circles.listFintype Intervals.listFintype Intervals.decEq

noncomputable section

namespace OpenClosedWord

/-- The successor of the annulus with one circle and, on its other boundary cycle, an incoming
and an outgoing interval. -/
def actionSucc : Perm (HomIntervals (circle ⊗ interval) interval) :=
  swap (Sum.inl secondInterval) (Sum.inr firstInterval)

namespace PlanarGenerators

variable (G : PlanarGenerators)

/-- The zipper preserves the unit. -/
theorem one_ι : G.oneC ≫ G.ι = G.oneA :=
  IsPlanar.eq (G.isPlanar_oneC.comp G.isPlanar_ι nonempty_circle 6 (by decide) (by decide))
    G.isPlanar_oneA

/-- The zipper preserves the multiplication. -/
theorem mul_ι : G.mulC ≫ G.ι = (G.ι ⊗ₘ G.ι) ≫ G.mulA := by
  have hl : IsPlanar (G.mulC ≫ G.ι) 1 :=
    G.isPlanar_mulC.comp G.isPlanar_ι nonempty_circle 6 (by decide) (by decide)
  exact hl.eq (G.isPlanar_ι.tensor_comp G.isPlanar_ι G.isPlanar_mulA nonempty_interval
    nonempty_interval 6 (by decide) (by decide))

/-- The opposite multiplication of intervals. -/
theorem isPlanar_mulOp : IsPlanar ((β_ interval interval).hom ≫ G.mulA) mulOpSucc :=
  G.isPlanar_mulA.braiding_comp nonempty_interval_tensor 6 (by decide) (by decide)

/-- The zipper lands in the centre. -/
theorem knowledge :
    G.ι ▷ interval ≫ G.mulA = G.ι ▷ interval ≫ (β_ interval interval).hom ≫ G.mulA := by
  have hl : IsPlanar ((G.ι ⊗ₘ 𝟙 interval) ≫ G.mulA) actionSucc :=
    G.isPlanar_ι.tensor_comp isPlanar_id_interval G.isPlanar_mulA nonempty_interval
      nonempty_interval 6 (by decide) (by decide)
  have hr : IsPlanar ((G.ι ⊗ₘ 𝟙 interval) ≫ (β_ interval interval).hom ≫ G.mulA) actionSucc :=
    G.isPlanar_ι.tensor_comp isPlanar_id_interval G.isPlanar_mulOp nonempty_interval
      nonempty_interval 6 (by decide) (by decide)
  rw [← tensorHom_id]
  exact hl.eq hr

/-- The cozipper is adjoint to the zipper. -/
theorem duality :
    circle ◁ G.ιStar ≫ G.mulC ≫ G.counitC = G.ι ▷ interval ≫ G.mulA ≫ G.counitA := by
  have hc : IsPlanar (G.mulC ≫ G.counitC) 1 :=
    G.isPlanar_mulC.comp G.isPlanar_counitC nonempty_circle 6 (by decide) (by decide)
  have ha : IsPlanar (G.mulA ≫ G.counitA) pairingSucc :=
    G.isPlanar_mulA.comp G.isPlanar_counitA nonempty_interval 6 (by decide) (by decide)
  have hl : IsPlanar ((𝟙 circle ⊗ₘ G.ιStar) ≫ G.mulC ≫ G.counitC) 1 :=
    isPlanar_id_circle.tensor_comp G.isPlanar_ιStar hc nonempty_circle nonempty_circle 6
      (by decide) (by decide)
  have hr : IsPlanar ((G.ι ⊗ₘ 𝟙 interval) ≫ G.mulA ≫ G.counitA) 1 :=
    G.isPlanar_ι.tensor_comp isPlanar_id_interval ha nonempty_interval nonempty_interval 6
      (by decide) (by decide)
  rw [← tensorHom_id, ← id_tensorHom]
  exact hl.eq hr

/-- The Cardy condition. -/
theorem cardy :
    G.comulA ≫ (β_ interval interval).hom ≫ G.mulA = G.ιStar ≫ G.ι := by
  have hl : IsPlanar (G.comulA ≫ (β_ interval interval).hom ≫ G.mulA) 1 :=
    G.isPlanar_comulA.comp G.isPlanar_mulOp nonempty_interval_tensor 6 (by decide) (by decide)
  exact hl.eq (G.isPlanar_ιStar.comp G.isPlanar_ι nonempty_circle 6 (by decide) (by decide))

end PlanarGenerators

end OpenClosedWord
