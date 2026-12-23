import Canon.Lemmas.ClassicalLanglands.Connection.AbelianCommutative
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.QuotientGroup
import Canon.Lemmas.ClassicalLanglands.Mukai.Translates.PicZeroFibres
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Square
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.TrivialOnReduced
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiFunctions
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Biextension
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Dual.RigidifiedDescent

/-!
# The Poincaré bundle on the quotient by translations fixing a line bundle

Let `A` be an abelian variety over an algebraically closed field of characteristic zero, `λ` the
class of a line bundle and `G` a finite group of rational points whose translations fix `λ`. The
bundle `λ(x + y) - λ(x) - λ(y)` on `A × A` is invariant under `G` in the second variable, so it
descends to a rigidified bundle on `A × (A/G)`. Its fibres are in `Pic⁰` as it has a trivial one,
and this gives the theorem of the square, so addition in `A/G` is the tensor product.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Opposite

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme Modules Scheme.LineClass Autoduality

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))}

/-- Functions on the opens of a base are all functions over their preimages, for a proper integral
scheme with a rational point. -/
theorem surjective_app_snd_of_isIntegral [IsAlgClosed k] [IsProper A.hom]
    [AlgebraicGeometry.IsIntegral A.left]
    (x : 𝟙_ _ ⟶ A) (T : Over (Spec (CommRingCat.of k))) (V : T.left.Opens) :
    Function.Surjective ((snd A T).left.app V) :=
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : QuasiSeparatedSpace A.left := quasiSeparatedSpace_of_quasiSeparated A.hom
  surjective_app_snd (IsPullback.of_hasPullback A.hom T.hom)
    (bijective_appTop_of_universallyClosed A.hom) (sectionAlong x T).left (sectionAlong_snd x T) V

/-- Rigidified bundles with isomorphic bundles are isomorphic when the projection has no other
functions. -/
theorem RigidifiedLineBundle.isomorphic_of_iso {B : Scheme.{u}} {X S : Over B}
    {x : 𝟙_ (Over B) ⟶ X}
    (hS : ∀ (U : Over B) (V : U.left.Opens), Function.Surjective ((snd X U).left.app V))
    {L L' : RigidifiedLineBundle x S} (e : L.bundle.1 ≅ L'.bundle.1) : L.Isomorphic L' := by
  obtain ⟨e', he'⟩ := exists_iso_map_eq x hS L.bundle.2 L'.bundle.2 (.of_iso e)
    (L.rigidification ≪≫ L'.rigidification.symm)
  refine ⟨e', ?_⟩
  rw [he']
  simp

/-- A rational point of the target of a surjection of schemes locally of finite type over an
algebraically closed field comes from a rational point of the source. -/
theorem exists_point_comp_eq [IsAlgClosed k] {B : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType A.hom] [LocallyOfFiniteType B.hom] {q : A ⟶ B}
    (hq : Function.Surjective q.left) (b : 𝟙_ _ ⟶ B) : ∃ y : 𝟙_ _ ⟶ A, y ≫ q = b := by
  have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) A.hom
  obtain ⟨z, hz⟩ : ∃ z, z = b.left (IsLocalRing.closedPoint k) := ⟨_, rfl⟩
  have hzc : IsClosed ({z} : Set B.left) := by
    have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    have : IsClosedImmersion b.left := isClosedImmersion_of_comp_eq_id _ _ (Over.w b)
    convert b.left.isClosedEmbedding.isClosed_range using 1
    exact (Set.range_eq_singleton_iff.2 fun x =>
      (congrArg b.left (Subsingleton.elim (α := PrimeSpectrum k) x _)).trans hz.symm).symm
  obtain ⟨c, hcz, hc⟩ := nonempty_inter_closedPoints (Z := q.left ⁻¹' {z}) (hq z)
    (hzc.preimage q.left.continuous).isLocallyClosed
  refine ⟨Over.homMk (pointOfClosedPoint A.hom c hc) (pointOfClosedPoint_comp _ _ _),
    Over.OverMorphism.ext (ext_of_apply_closedPoint_eq B.hom ?_ (Over.w b) ?_)⟩
  · change (pointOfClosedPoint A.hom c hc ≫ q.left) ≫ B.hom = 𝟙 _
    rw [Category.assoc, Over.w q, pointOfClosedPoint_comp]
  · change q.left (pointOfClosedPoint A.hom c hc (IsLocalRing.closedPoint k)) = _
    exact (congrArg q.left (pointOfClosedPoint_apply _ _ _ _)).trans
      ((show q.left c = z from hcz).trans hz)

end SatakeTheory.RankOne.AlgebraicGeometry
