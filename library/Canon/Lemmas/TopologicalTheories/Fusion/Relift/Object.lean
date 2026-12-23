/-
A half-braided point reached from an image through a symmetric quotient is an image.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreAveraging
import Canon.Lemmas.TopologicalTheories.Fusion.CentreSplit
import Canon.Lemmas.TopologicalTheories.Fusion.Detection.Preimage
import Canon.Lemmas.TopologicalTheories.Fusion.Relift.Equivariant
import Canon.Lemmas.TopologicalTheories.Fusion.Relift.Invisible
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.HomCategory

/-!
# Relifting a point

Let a point see all 2-morphisms, so that the degrees fixing it are invisible and central. An
object with a single fixed summand in the degree of a summand of an image, whose scalars differ
from those of the image by a quotient that is symmetric on the fixing degrees up to weights, is
equivalent in the centre to an image, even when some degree other than the unit fixes the point.

## Main results

* `FarTopology.Fusion.Relift.exists_equivalence_of_symmetric`: the object.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.Relift

open HigherFusion HigherFusion.GradedTwoVect FarTopology.Fusion.TwistedCentre Detection

variable {k : Type z} [Field k] [IsAlgClosed k] {G : Type} [Group G] [Fintype G]
  {ω : (Fin 4 → G) → kˣ} {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z]
  {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω)}
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)] (D : PointData K)
  (hK : K.toPseudofunctor.IsLinear k) (hMZ : MZ.IsLinear k) (hG : (Fintype.card G : k) ≠ 0)
  (hdom : ∀ ⦃b b' : Z⦄ (t : K.obj b ⟶ K.obj b'),
    ∃ (f : b ⟶ b') (e : t ⟶ K.map f) (p : K.map f ⟶ t), e ≫ p = 𝟙 t)
  (hcov : ∀ g : G, ∃ (d : Z) (i : (K.obj d).ι), (K.obj d).deg i = g)

omit [IsAlgClosed k] in
include D hK hMZ hG in
/-- The degrees fixing the point are invisible. -/
theorem isInvisible_of_mem_stabilizer {x : G} (hx : x ∈ pointStabilizer D.r) : IsInvisible K x :=
  isInvisible_of_conj_point (D.unitPoint hK hG)
    (fun _ _ f f' => (D.bijective_point hK hMZ hG f f').2) hx

/-- The weights of a degree, one if it is visible. -/
def weightUnit (b : Z) (x : G) (l : (K.obj b).ι) : kˣ :=
  if hx : IsInvisible K x then Units.mk0 _ (weight_ne_zero hx hdom hcov b l) else 1

include D hK hMZ hG in
/-- **A point with a symmetric quotient against a summand of an image is an image.** -/
theorem exists_equivalence_of_symmetric [∀ b b' : Z, IsIdempotentComplete (b ⟶ b')]
    (hsplit : SeparableMonadsSplit Z)
    {b : Z} (i : (K.obj b).ι) {a' : GradedTwoVect k G} (h' : TwoHalfBraiding (monoidal ω hω) a')
    (j : a'.ι) (huniq : ∀ l, l = j) (hd : a'.deg j = (K.obj b).deg i)
    (hsym : ∀ x ∈ pointStabilizer D.r, ∀ g,
      ratio (K.halfBraiding b) h' g x i j *
          weightUnit hdom hcov b x (perm (K.halfBraiding b) g i) =
        ratio (K.halfBraiding b) h' x g i j * weightUnit hdom hcov b x i) :
    ∃ (y : Z) (f : TwoHalfBraiding.Hom (K.halfBraiding y) h')
      (e : Bicategory.Equivalence (K.obj y) a'), e.hom = f.hom := by
  have hinv := fun {x : G} (hx : x ∈ pointStabilizer D.r) =>
    isInvisible_of_mem_stabilizer D hK hMZ hG hx
  obtain ⟨l, E, c, htgt, ⟨q⟩, hact, hscal⟩ := exists_equivariant (K.halfBraiding b) h' hd
    (fun g => huniq _) (N := pointStabilizer D.r)
    (fun x hx => Subgroup.mem_center_iff.2 fun g => ((hinv hx).mem_center hcov g).symm)
    (fun x hx => (hinv hx).perm_eq b i) (weightUnit hdom hcov b) hsym
  obtain ⟨σ, hσ⟩ := E.exists_section (K.halfBraiding b) h' hG
    fun m => ⟨q, (htgt q).trans (huniq m).symm⟩
  have := D.faithful_lift hK hMZ hG b b
  have := D.full_lift hK hMZ hG b b
  refine CentralHomomorphism.exists_equivalence_of_splitCounit_of_essImage K (b₀ := b)
      (X := ⟨a', h'⟩) hsplit
    (fun X Y => (isFiniteSemisimple_hom X Y).1.toIsIdempotentComplete)
    E.adjunction hσ ?_
  let t : TwoHalfBraiding.Hom (K.halfBraiding b) (K.halfBraiding b) :=
    HalfBraided.compHom (X := ⟨K.obj b, K.halfBraiding b⟩) (Y := ⟨a', h'⟩)
      (W := ⟨K.obj b, K.halfBraiding b⟩) E.toHom E.transpose.toHom
  obtain ⟨f, e, p, hep⟩ := hdom t.hom
  refine D.mem_essImage_of_fixed hK hMZ hG t (f := f) e p hep fun x hx => ?_
  refine conj_comp_transpose_eq (hinv hx) hdom hcov (fun m => (huniq _).trans (huniq m).symm) E
    (hact x hx) (κ := (c x : k)) (fun m => ?_) e
  have h := congrArg Units.val (hscal x hx m)
  rwa [Units.val_mul, weightUnit, dif_pos (hinv hx), Units.val_mk0] at h

end FarTopology.Fusion.Relift

end
