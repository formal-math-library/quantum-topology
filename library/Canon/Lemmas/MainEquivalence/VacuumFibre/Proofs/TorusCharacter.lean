import Canon.ClassicalLanglands.SquareRootDet.Proofs
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Points
import Canon.Lemmas.MainEquivalence.Centre.PointCharacters
import Canon.Lemmas.MainEquivalence.VacuumFibre.RadicalPoints
import Canon.Lemmas.MainEquivalence.VacuumFibre.RotationMap

/-!
# The torus acts on the determinant line by a square

The determinant line on bundles for the Borel subgroup comes from torus bundles, where it is the
square of a line `R`. So a constant point of the torus acts on the determinant line, along the
rotation of a bundle with a fixed torus bundle, by the square of its action on `R` at the torus
bundle. The latter is a character of the torus. It is trivial at the points that act trivially on
the Lie algebra of the unipotent radical, from which `R` is formed.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_map_group_eq_smul`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus
  LanglandsStatement MainEquivalence.LeviTwist
open BunUnipotent (charPoint)
open BunUnipotent.Cospan (affineBase)
open Multiplicative (ofAdd)
open FurtherNotions.BunCentre (constant)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

section Points

variable {k Λ : Type u} [Field k] [AddCommGroup Λ]

/-- The point of a split torus with given values of the characters. -/
def torusPoint : (Multiplicative Λ →* kˣ) →*
    (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k (AddMonoidAlgebra k Λ)) :=
  MonoidHom.mk' (fun t => inv (toUnit ((Spec (.of k)).asOver (Spec (CommRingCat.of k)))) ≫
    algHomEquivSpec (SplitTorus.convEquiv k k t).ofConv) fun s t => by
      rw [map_mul, algHomEquivSpec_mul, MonObj.comp_mul]

/-- The values of this point over an algebra. -/
theorem toUnit_torusPoint (t : Multiplicative Λ →* kˣ) (A : CommAlgCat.{u} k) :
    toUnit (affineBase A) ≫ torusPoint t =
      charPoint ((algebraMap k A).toMonoidHom.comp ((Units.coeHom k).comp t)) := by
  let K := (Spec (.of k)).asOver (Spec (CommRingCat.of k))
  have h : toUnit (affineBase A) ≫ torusPoint t = algHomEquivSpec (Algebra.ofId k A) ≫
      algHomEquivSpec (SplitTorus.convEquiv k k t).ofConv :=
    (congrArg (· ≫ torusPoint t) (toUnit_unique (toUnit (affineBase A))
      (algHomEquivSpec (Algebra.ofId k A) ≫ toUnit K))).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (IsIso.hom_inv_id_assoc (toUnit K) _)))
  refine h.trans ((algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec ?_))
  refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
  simp [SplitTorus.convEquiv]

/-- The values of the rational point of the group that agrees with this point. -/
theorem apply_single_of_constant {t : Multiplicative Λ →* kˣ}
    {g : WithConv (AddMonoidAlgebra k Λ →ₐ[k] k)}
    (hg : ∀ T, constant g T = toUnit T ≫ torusPoint t ≫ 𝟙 _) (χ : Λ) :
    g.ofConv (AddMonoidAlgebra.single χ 1) = t (ofAdd χ) := by
  let K := (Spec (.of k)).asOver (Spec (CommRingCat.of k))
  have h₁ : constant g K = algHomEquivSpec ((Algebra.ofId k k).comp g.ofConv) :=
    Over.OverMorphism.ext (Spec.map_comp _ _).symm
  have h₂ : toUnit K ≫ torusPoint t ≫ 𝟙 _ = algHomEquivSpec (SplitTorus.convEquiv k k t).ofConv :=
    (congrArg (toUnit K ≫ ·) (Category.comp_id _)).trans (IsIso.hom_inv_id_assoc (toUnit K) _)
  have h := algHomEquivSpec.injective (h₁.symm.trans ((hg K).trans h₂))
  refine (AlgHom.congr_fun h (AddMonoidAlgebra.single χ 1)).trans ?_
  simp [SplitTorus.convEquiv]

end Points

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (F : SchemeTorsor P.toBorelTorus.torusGroup X) {L : StackLine (bunStack X (hopfGroup k H))}

/-- **The torus acts on the determinant line by the square of a character**, along the rotations of
bundles with a fixed torus bundle. The character is trivial where the positive roots are. -/
theorem exists_forall_map_group_eq_smul (hG : IsReductive k H) (hL : IsDetLine L)
    {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom)) :
    ∃ r : (Multiplicative Λ →* kˣ) →* kˣ,
      (∀ t, (∀ α ∈ P.positiveRoots, t (ofAdd α) = 1) → r t = 1) ∧
      ∀ (a : BunUnipotentPoint P.toBorelTorus X F) (t : Multiplicative Λ →* kˣ) (u : a ⟶ a.rotate
        ((algebraMap k a.borel.algebra).toMonoidHom.comp ((Units.coeHom k).comp t))),
        u.borel.map = 𝟙 a.borel.algebra → ∀ y : L.module a.groupPoint, L.map u.group y =
          algebraMap k ((bunStack X (hopfGroup k H)).p.obj a.groupPoint) (r t * r t : kˣ) • y := by
  obtain ⟨lG, lR, ⟨i₁⟩, ⟨i₂⟩, -⟩ := squareRoot_determinant_bunInduced hG P.toBorelTorus X θ hθ hθω
  let q : BunInduced P.toBorelTorus X ⥤ Bun X P.torusGroup := BunInduced.toBunTorus
  have h {R R' : StackModule (Bun.toBase (C := X) (G := P.torusGroup))} (e : R ≅ R') :
      R.pullback q ≅ R'.pullback q := (StackModule.pullbackFunctor q).mapIso e
  have i := i₁.trans (h i₂)
  obtain ⟨r, hr⟩ := exists_actsBy (H := AddMonoidAlgebra k Λ)
    (isCentralPoint_torus (P := P.toBorelTorus)) lR F
  obtain ⟨e⟩ := nonempty_iso_sectionsLine hL lG
  refine ⟨r.comp torusPoint, fun t ht => ?_, fun a t u hu y => ?_⟩
  · have h₁ (g : WithConv (AddMonoidAlgebra k Λ →ₐ[k] k))
        (hg : ∀ T, constant g T = toUnit T ≫ torusPoint t ≫ 𝟙 _) :
        pointOp P.radicalComodule g = LinearMap.id := P.pointOp_radicalComodule fun α hα =>
      (apply_single_of_constant hg α).trans (congrArg Units.val (ht α hα))
    exact Units.ext ((hr (CommAlgCat.of k k) (torusPoint t)).eq_one h₁)
  · have h₁ := (hr a.borel.algebra (torusPoint t)).tensor
    have h₂ := toUnit_torusPoint t a.borel.algebra
    have h₃ := map_group_eq_smul u hu h₂ lG (lR.tensor lR) i h₁
    exact (e.app a.groupPoint).injective ((e.naturality u.group y).trans
      ((h₃ (e.app a.groupPoint y)).trans ((e.app a.groupPoint).map_smul _ y).symm))

end SatakeTheory.MainEquivalence

end
