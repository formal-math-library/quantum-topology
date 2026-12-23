import Canon.Lemmas.ClassicalLanglands.Picard.Functor.Classifying
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.BundleMaps
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.TorusReductive
import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Canon.Lemmas.SatakeTheory.Values.CoordinatesNear
import Canon.Lemmas.SatakeTheory.VacuumChart.CharacterBundle
import Canon.Lemmas.SatakeTheory.VacuumChart.LiftingSubmersive

/-!
# Families of torsors of a split torus whose members are different

Every torsor of a split torus on a curve lies in a family over a smooth domain, with coordinates
and onto Kodaira–Spencer map, that is determined by its line bundles: a map out of the base is
determined by the pullback of the family.

## Main results

* `SatakeTheory.CoarseFunctor.exists_coordinates_isClassifying`: classifying families of line bundles
  over smooth domains.
* `SatakeTheory.CoarseFunctor.isSubmersive_of_isClassifying`: families whose line bundles are smooth
  pullbacks of classifying ones are submersive.
* `SatakeTheory.CoarseFunctor.exists_injective_torusChart`: **families of different torsors**.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands.BunG DerivedGeometry
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open ClassicalLanglands.Picard.TwoChartCurve (IsClassifying BundleClass Bundle exists_isClassifying)
open LanglandsSpectral (ChartFamily)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {C : TwoChartCurve k}

/-- **Finitely many line bundles are members of a classifying family over a smooth domain** with
coordinates. -/
theorem exists_coordinates_isClassifying [IsAlgClosed k] {n : ℕ} (a₀ : Fin n → C.BundleClass k) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B) (m : ℕ)
      (c : CoordinateSystem k B (Fin m)) (z : B →ₐ[k] k) (a : Fin n → C.BundleClass B),
      Algebra.Smooth k B ∧ RingHom.ker z = Ideal.span (Set.range c.coord) ∧ IsClassifying a ∧
        ∀ i, .pullback z (a i) = a₀ i := by
  obtain ⟨A, _, _, z, a, hA, ha, hz⟩ := exists_isClassifying a₀
  have : Algebra.Smooth k A := ⟨ha.formallySmooth, Algebra.FinitePresentation.of_finiteType.1 hA⟩
  obtain ⟨B, _, _, _, m, c, f, z', hB, hf, -, rfl, hc⟩ := exists_coordinateSystem_near z (t := 1)
    (map_one z ▸ one_ne_zero)
  exact ⟨B, inferInstance, inferInstance, inferInstance, m, c, z', _, hB, hc,
    ha.of_isStandardOpenImmersion hf, fun i ↦ by rw [BundleClass.pullback_pullback, hz]⟩

variable {Λ R R' : Type u} [AddCommGroup Λ] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- Families of torsors of a split torus have a map over a map of algebras if and only if the line
bundles of a basis of the characters of the second one are pullbacks. -/
theorem nonempty_hom_iff {ι : Type*} (b : Module.Basis ι ℤ Λ)
    {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C R}
    {V : TwoChartTorsor (AddMonoidAlgebra k Λ) C R'} {φ : R →ₐ[k] R'} :
    Nonempty (TwoChartTorsor.Hom φ U V) ↔
      ∀ i, BundleClass.pullback φ (.mk (characterBundle U (b i))) =
        .mk (characterBundle V (b i)) :=
  ⟨fun ⟨h⟩ i ↦ BundleClass.mk_eq_mk_iff.2 (characterMap (b i) h).nonempty_iso,
    fun h ↦ nonempty_hom_of_characterBundle b fun i ↦
      (Bundle.toPullback φ _).postcompIso (BundleClass.mk_eq_mk_iff.1 (h i)).some⟩

/-- A family of torsors of a split torus has an onto Kodaira–Spencer map if its line bundles are the
pullbacks of a classifying family along a smooth map. -/
theorem isSubmersive_of_isClassifying [Module.Finite ℤ Λ] {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)
    {B : Type u} [CommRing B] [Algebra k B] {a : Fin n → C.BundleClass B} (ha : IsClassifying a)
    {f : B →ₐ[k] R} (hf : f.toRingHom.FormallySmooth)
    {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C R}
    (hU : ∀ i, .pullback f (a i) = BundleClass.mk (characterBundle U (b i))) : IsSubmersive U := by
  have := HopfAlgebra.finiteType_addMonoidAlgebra k Λ
  refine isSubmersive_of_forall_split fun t p hp hz ↦ ?_
  have hz₂ : RingHom.ker p.base.hom ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.mul_le]
    exact fun x hx y hy ↦ hz x y hx hy
  obtain ⟨χ₀, hχ₀, h⟩ := ha.exists_comp_eq (f := p.base.hom) hp
    (fun x hx ↦ mem_nilradical.2 ⟨2, (pow_two x).trans (hz x x hx hx)⟩)
    (fun i ↦ .mk (characterBundle t.family (b i))) (χ := f) fun i ↦
      ((nonempty_hom_iff b).1 ⟨p.map⟩ i).trans (hU i).symm
  let := f.toRingHom.toAlgebra
  let := χ₀.toRingHom.toAlgebra
  have : IsScalarTower k B R := .of_algebraMap_eq fun a ↦ (f.commutes a).symm
  have : IsScalarTower k B t.base := .of_algebraMap_eq fun a ↦ (χ₀.commutes a).symm
  have : Algebra.FormallySmooth B R := hf
  let q : t.base →ₐ[B] R := { p.base.hom with commutes' := DFunLike.congr_fun hχ₀ }
  let χ := (Algebra.FormallySmooth.liftOfSurjective (.id B R) q hp ⟨2, hz₂⟩).restrictScalars k
  have hχ : p.base.hom.comp χ = .id k R :=
    AlgHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply (.id B R) q hp ⟨2, hz₂⟩)
  have hχf : χ.comp f = χ₀ := AlgHom.ext (AlgHom.commutes _)
  obtain ⟨m⟩ := (nonempty_hom_iff (φ := χ) (U := U) b).2 fun i ↦ by
    rw [h, ← hχf, ← BundleClass.pullback_pullback, hU]
  let g : (⟨.of k R, U⟩ : ChartFamily (AddMonoidAlgebra k Λ) C) ⟶ t := ⟨CommAlgCat.ofHom χ, m⟩
  have : IsIso (g ≫ p).base := (CommAlgCat.hom_ext hχ : (g ≫ p).base = 𝟙 _) ▸ inferInstance
  have := ChartFamily.isIso_of_isIso_base (g ≫ p)
  exact ⟨inv (g ≫ p) ≫ g, by rw [Category.assoc, IsIso.inv_hom_id]⟩

variable [IsAlgClosed k] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Every torsor of a split torus lies in a family over a smooth domain with onto Kodaira–Spencer
map whose members are different.** -/
theorem exists_injective_torusChart (C : TwoChartCover X.hom)
    (U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C.toTwoChartCurve k) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B) (m : ℕ)
      (c : CoordinateSystem k B (Fin m)) (z : B →ₐ[k] k)
      (U : TwoChartTorsor (AddMonoidAlgebra k Λ) C.toTwoChartCurve B)
      (h : TwoChartTorsor.Hom z U U₀),
      Algebra.Smooth k B ∧ RingHom.ker z = Ideal.span (Set.range c.coord) ∧ IsSubmersiveAt h ∧
        ∀ (R : Type u) [CommRing R] [Algebra k R] (φ ψ : B →ₐ[k] R)
          (V : TwoChartTorsor (AddMonoidAlgebra k Λ) C.toTwoChartCurve R),
          Nonempty (TwoChartTorsor.Hom φ U V) → Nonempty (TwoChartTorsor.Hom ψ U V) → φ = ψ := by
  have := HopfAlgebra.finiteType_addMonoidAlgebra k Λ
  let b := Module.finBasis ℤ Λ
  obtain ⟨B, _, _, _, m, c, z, a, hB, hc, ha, hz⟩ := exists_coordinates_isClassifying
    fun i ↦ BundleClass.mk (characterBundle U₀ (b i))
  have := LanglandsSatake.isDomain_tensorProduct (k := k) B C.toTwoChartCurve.A₀
  have := LanglandsSatake.isDomain_tensorProduct (k := k) B C.toTwoChartCurve.A₁
  have := LanglandsSatake.isDomain_tensorProduct (k := k) B C.toTwoChartCurve.A
  choose L hL using fun i ↦ BundleClass.mk_surjective (a i)
  obtain ⟨U, hU⟩ := exists_characterBundle_iso b L
  have hUa : (fun i ↦ BundleClass.mk (characterBundle U (b i))) = a :=
    funext fun i ↦ (BundleClass.mk_eq_mk_iff.2 (hU i)).trans (hL i)
  obtain ⟨h⟩ := (nonempty_hom_iff (U := U) (V := U₀) (φ := z) b).2 fun i ↦
    (congrArg _ (congrFun hUa i)).trans (hz i)
  refine ⟨B, inferInstance, inferInstance, inferInstance, m, c, z, U, h, hB, hc,
    (isSubmersive_of_isClassifying b (hUa ▸ ha) (.of_bijective Function.bijective_id)
      ((nonempty_hom_iff b).1 ⟨.id U⟩)).isSubmersiveAt
      (fun x ↦ ⟨algebraMap k _ x, z.commutes x⟩) h, fun R _ _ φ ψ V hφ hψ ↦ ?_⟩
  have hφ := (nonempty_hom_iff b).1 hφ
  have hψ := (nonempty_hom_iff b).1 hψ
  exact ha.algHom_ext fun i ↦ by rw [← hUa, hφ, hψ]

end SatakeTheory.CoarseFunctor
