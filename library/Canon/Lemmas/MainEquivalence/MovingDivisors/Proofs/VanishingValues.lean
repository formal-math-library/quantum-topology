import Canon.Lemmas.MainEquivalence.CasselmanShalika.RadicalRoots
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.HighestSupport
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ProductValues
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.StratumProducts

/-!
# Vanishing values of products of kernels

Let a sheaf on pairs of bundles have the values of products of kernels, and let the kernels belong
to the orbits of multiples of a dominant cocharacter `κ`. At a pair over a smooth domain, let the
second bundle come from the first one by the loops `t ^ (- n κ) u` at framed points, with `u` in the
unipotent radical of a Borel subgroup. If one of the `u` has a pole, the sheaf is zero over an open
part of an extension of the domain.

## Main result

* `SatakeTheory.MainEquivalence.exists_isZero_of_hasLoops`
-/

noncomputable section

universe w u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry
open LanglandsStatement LanglandsSpectral LanglandsSatake HopfAlgebra MainEquivalence
open SatakeTheory.OneLabel
open ClassicalLanglands (pushforwardDModule bunStack BunPoint)
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor)
open DerivedGeometry.Prestack (QCoh SheafClasses)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

namespace SatakeTheory.MainEquivalence

/-- A sheaf whose class has a factor zero is zero. -/
theorem isZero_of_toSkeleton_eq_mul {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    {M N : sheafColours Y} {c : SheafClasses Y} (h : toSkeleton M = c * toSkeleton N)
    (hN : IsZero N) : IsZero M := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep c
  exact (Tori.isZero_tensor_sheafColours A hN).of_iso
    (Skeleton.isoOfEq (h.trans (Skeleton.toSkeleton_tensorObj A N).symm))

/-- Retracts of zero objects are zero. -/
theorem isZero_of_retract {C : Type*} [Category* C] {M N : C} (r : Retract M N) (hN : IsZero N) :
    IsZero M where
  unique_to A := ⟨⟨⟨r.i ≫ hN.to_ A⟩, fun f =>
    (r.retract_assoc f).symm.trans (congrArg (r.i ≫ ·) (hN.eq_to _))⟩⟩
  unique_from A := ⟨⟨⟨hN.from_ A ≫ r.r⟩, fun f =>
    ((Category.comp_id f).symm.trans (congrArg (f ≫ ·) r.retract.symm)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ r.r) (hN.eq_from _)))⟩⟩

/-- Nonzero functions on a smooth domain are invertible on an open part. -/
theorem exists_isUnit_of_ne_zero {k : Type u} [Field k] {A : CommAlgCat.{u} k} [Algebra.Smooth k A]
    [IsDomain A] {z : A} (hz : z ≠ 0) : ∃ (B : CommAlgCat.{u} k) (r : A ⟶ B), Algebra.Smooth k B ∧
      IsDomain B ∧ Function.Injective r.hom ∧ IsUnit (r.hom z) := by
  have h := powers_le_nonZeroDivisors_of_noZeroDivisors hz
  have : Algebra.Smooth A (Localization.Away z) := .of_isLocalization_Away z
  exact ⟨.of k (Localization.Away z), CommAlgCat.ofHom (IsScalarTower.toAlgHom k A _),
    .comp k A (Localization.Away z), IsLocalization.isDomain_localization h,
    IsLocalization.injective _ h, IsLocalization.Away.algebraMap_isUnit z⟩

section Loops

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {A B A' : CommAlgCat.{u} k}

/-- Loops over composites of maps of algebras. -/
theorem loops_ofUnit_comp (f : A ⟶ B) (f' : B ⟶ A') (g : LoopGroup k H A) :
    (DiscChange.ofUnit f' 1).loops H ((DiscChange.ofUnit f 1).loops H g) =
      (DiscChange.ofUnit (f ≫ f') 1).loops H g := by
  rw [DiscChange.ofUnit_comp_one, DiscChange.loops_comp]

/-- The coefficients of loops over other algebras. -/
theorem loops_ofUnit_apply (f : A ⟶ B) (g : LoopGroup k H A) (a : H) :
    ((DiscChange.ofUnit f 1).loops H g).val.ofConv a =
      LaurentSeries.mapCoeffAlgHom f.hom (g.val.ofConv a) := by
  rw [DiscChange.loops_ofUnit_one]
  rfl

end Loops

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H]
  {ρ : MatrixRealisation k H} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {C : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hC : C.crystal = levelCrystal ρ P E) [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {κ : Λ →+ ℤ} {V : ℕ → ρ.SatakeCategory P} (hκ : P.IsDominant κ)
  (hV : ∀ n, 0 < n → ∃ m, ρ.IsIntersectionCohomologySystem P m (V n) ∧
    P.grassmannianPoint (-(n • κ)) ∈ P.arcOrbit m)
  {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base}
  (R : RootDecomposition P.torus D.P) (htor : D.torus = P.torus)
  (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i})
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}

include hE hC hH hκ hV R htor hlpos hpos in
/-- **Sheaves with the values of products of kernels vanish** after an extension where one of the
loops of the unipotent radical has a pole. -/
theorem exists_isZero_of_hasLoops
    {K : sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham}
    (hK : HasProductValues C D s V K) {a : (rootedPairsOff L s.partToBase s.partToCurve).obj}
    [Algebra.Smooth k a.fst.point.fst.algebra] [IsDomain a.fst.point.fst.algebra] {J : Type u}
    [Fintype J] {F : J → FramedPoint a.fst.point.fst} (hF : AreApart fun j => (F j).point)
    {n : J → ℕ} (hn : ∀ j, 0 < n j)
    (hz : (s.pullback (X ◁ (algSpec (.of k)).map (rootStructure a.fst).op)).HasZeros
      (fun i : Σ j, Fin (n j) => (F i.1).point))
    {u : J → LoopGroup k H a.fst.point.fst.algebra}
    (hu : ∀ j, ∀ a ∈ P.radical, (u j).val.ofConv a = 0)
    (hl : PartialBundle.HasLoops (f := rootStructure a.fst) (g := rootStructure a.snd) a.iso.hom F
      fun j => (DiscChange.ofUnit a.iso.hom.map 1).loops H
        ((constantLoop k H a.fst.point.fst.algebra (P.loopPoint (n j • κ)))⁻¹ * u j)) {j : J}
    (hj : u j ∉ (ArcGroup.toLoopGroup k H a.fst.point.fst.algebra).range) :
    ∃ (b : (rootedPairsOff L s.partToBase s.partToCurve).obj) (m : a ⟶ b),
      Algebra.Smooth k b.fst.point.fst.algebra ∧ IsDomain b.fst.point.fst.algebra ∧
        Function.Injective m.fst.point.fst.map.hom ∧
          IsZero ((colourPullback (deRhamMap (pointsTo b))).obj K) := by
  classical
  have hcoeff : ∃ (x : H) (i : ℤ), i < 0 ∧ ((u j).val.ofConv x).coeff i ≠ 0 := by
    by_contra! h
    exact hj (mem_range_toLoopGroup_of_coeff h)
  obtain ⟨x, i, hi, hx⟩ := hcoeff
  let A := a.fst.point.fst.algebra
  let e₀ : MvPolynomial PEmpty.{u + 1} A ≃ₐ[k] A :=
    (MvPolynomial.isEmptyAlgEquiv A PEmpty.{u + 1}).restrictScalars k
  let e : CommAlgCat.of k (MvPolynomial PEmpty.{u + 1} A) ≅ A := CommAlgCat.isoMk e₀
  let u' (j : J) : LoopGroup k H (CommAlgCat.of k (MvPolynomial PEmpty.{u + 1} A)) :=
    (DiscChange.ofUnit e.inv 1).loops H (u j)
  have h₁ : CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (MvPolynomial PEmpty.{u + 1} A)) ≫
      e.hom = 𝟙 A := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun y => ?_)
    exact (MvPolynomial.isEmptyAlgEquiv A PEmpty.{u + 1}).commutes y
  have h₃ : PartialBundle.HasLoops (secondArrow s (𝟙 a.fst)) F (fun j =>
      ((DiscChange.ofUnit (𝟙 A ≫ a.iso.hom.map) 1).loops H
        (constantLoop k H A (P.loopPoint (n j • κ))))⁻¹ *
          (DiscChange.ofUnit (e.hom ≫ a.iso.hom.map) 1).loops H (u' j)) := by
    have e₁ : secondArrow s (𝟙 a.fst) = a.iso.hom :=
      (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
    rw [e₁]
    refine (congrArg (PartialBundle.HasLoops _ F) (funext fun j => ?_)).mp hl
    refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ((map_inv _ _).trans ?_) ?_)
    · exact congrArg (fun f => ((DiscChange.ofUnit f 1).loops H _)⁻¹) (Category.id_comp _).symm
    · exact (congrArg (fun f => (DiscChange.ofUnit f 1).loops H (u j))
        (e.inv_hom_id_assoc _).symm).trans (loops_ofUnit_comp e.inv _ (u j)).symm
  have h₄ (j : J) (y) (hy : y ∈ P.radical) : (u' j).val.ofConv y = 0 := by
    rw [loops_ofUnit_apply, hu j y hy, map_zero]
  obtain ⟨R', q, N, hR, hR', hq, h⟩ := hK (𝟙 a.fst) e ‹_› ‹_› inferInstance h₁ hF hn hz
    (fun j => exists_eq_prod_of_radical R htor hlpos hpos (h₄ j)) h₃
  obtain ⟨B, r, hB, hB', hr, hry⟩ : ∃ (B : CommAlgCat.{u} k) (r : R' ⟶ B), Algebra.Smooth k B ∧
      IsDomain B ∧ Function.Injective r.hom ∧
        IsUnit (r.hom (q.hom (((u j).val.ofConv x).coeff i))) :=
    exists_isUnit_of_ne_zero ((map_ne_zero_iff _ hq).2 hx)
  obtain ⟨b', m, hm⟩ := ClassicalPrestack.exists_lift _ a (q ≫ r)
  have e₁ := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ m hm
  obtain rfl : b'.fst.point.fst.algebra = B := e₁
  have hm' : m.fst.point.fst.map = q ≫ r := (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ m hm).trans
    ((Category.id_comp _).trans (Category.comp_id _))
  obtain ⟨Y, hY, ⟨ρ'⟩⟩ := h m r ((Category.id_comp _).trans hm')
  refine ⟨b', m, hB, hB', hm' ▸ hr.comp hq, ?_⟩
  have hY' : IsZero Y := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_left_comm, mul_comm] at hY
    refine isZero_of_toSkeleton_eq_mul hY ?_
    obtain ⟨m', h₅, h₆⟩ := hV (n j) (hn j)
    let v := (DiscChange.ofUnit (e.hom ≫ m.fst.point.fst.map) 1).loops H (u' j)
    have hv (y : H) : v.val.ofConv y =
        LaurentSeries.mapCoeffAlgHom m.fst.point.fst.map.hom ((u j).val.ofConv y) := by
      have h₇ : v = (DiscChange.ofUnit m.fst.point.fst.map 1).loops H (u j) :=
        (loops_ofUnit_comp e.inv _ (u j)).trans
          (congrArg (fun f => (DiscChange.ofUnit f 1).loops H (u j)) (e.inv_hom_id_assoc _))
      rw [h₇, loops_ofUnit_apply]
    have h₇ := isZero_satakeKernel_of_isUnit_coeff hE hC hH (κ := n j • κ) (u := v)
      (fun α hα => nsmul_nonneg (hκ α hα) (n j)) h₅ h₆
      (fun y hy => by rw [hv, hu j y hy, map_zero]) hi (a := x) (by
        rw [hv]
        exact hm' ▸ hry)
    have h₈ : (DiscChange.ofUnit ((𝟙 a.fst : a.fst ⟶ a.fst).point.fst.map ≫ m.fst.point.fst.map)
        1).loops H (constantLoop k H A (P.loopPoint (n j • κ))) =
          constantLoop k H b'.fst.point.fst.algebra (P.loopPoint (n j • κ)) :=
      (DiscChange.loops_ofUnit_one _ _).trans (map_constantLoop k H _ _)
    rw [← h₈] at h₇
    exact h₇
  exact isZero_of_retract ρ' hY'

end SatakeTheory.MainEquivalence

end
