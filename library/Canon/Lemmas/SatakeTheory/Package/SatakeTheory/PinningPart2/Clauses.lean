import Mathlib.RingTheory.LocalRing.Defs
import Canon.LanglandsStatement.Satake.PinnedEquivalence
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.PairedGrassmannian
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LieImage
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.RhoDegree

/-!
# Primitive classes and the centraliser of the principal nilpotent

For a pinned equivalence `(S, β)` of the Satake category with the representations of the dual
group, facts about the cup products of the classes of the affine Grassmannian give that the
primitive classes map, injectively in each finite sum, onto the centraliser of the principal
nilpotent.

## Main results

* `SatakeTheory.exists_isLieAlgebraImage`: the image of a primitive class.
* `SatakeTheory.mem_rhoEigenspace_of_isLieAlgebraImage`: its degree.
* `SatakeTheory.lieAlgebraImage_clauses`: the injectivity and the image in the centraliser.
* `SatakeTheory.exists_sum_isLieAlgebraImage`: the centraliser consists of images.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

open ClassicalLanglands DerivedGeometry LanglandsStatement HopfAlgebra CategoryTheory.FibreFunctor

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

section Abstract

variable {k : Type u} [Field k] [CharZero k] {X : Type u} [AddCommGroup X]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
      {φ : Hd →ₐc[k] AddMonoidAlgebra k (Module.Dual ℤ X)}
  {e : PointDerivation k Hd} {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear k C] {F : C ⥤ ModuleCat.{u} k} [F.Monoidal]
  {W : ∀ A : C, (X →+ ℤ) → Submodule k (F.obj A)} {c : F ⟶ F}
  {S : FDComod k Hd ⥤ C} [S.Braided] {β : S ⋙ F ≅ FDComod.forgetModule}
  (hS : IsPinnedEquivalence F (fun A (l : Module.Dual ℤ X) => W A l.toAddMonoidHom) c φ e S β)
  (η : F ⟶ F) (ξ : PointDerivation k Hd)
  (hηξ : ∀ V : FDComod k Hd, η.app (S.obj V) ≫ β.hom.app V =
    β.hom.app V ≫ ModuleCat.ofHom (PointDerivation.differential V ξ))

include hS hηξ in
/-- A vector whose endomorphism moves the weights by `a` in the values at `x` has degree `a`. -/
theorem mem_rhoEigenspace_of_app_mem (x : X) (a : ℕ)
    (hdeg : ∀ A l, ∀ v ∈ W A l, (η.app A).hom v ∈
      ⨆ (l' : X →+ ℤ) (_ : l' x = l x + a), W A l') :
    ξ ∈ rhoEigenspace φ (evalDegree k x) (a : k) := by
  refine mem_rhoEigenspace_of_shift _ _ _ _ fun V χ v hv => ?_
  rw [← hS.map_weight V χ] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  have h := Submodule.mem_map_of_mem (f := (β.hom.app V).hom) (hdeg _ _ w hw)
  rw [show (β.hom.app V).hom ((η.app (S.obj V)).hom w) =
      PointDerivation.differential V ξ ((β.hom.app V).hom w) from
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hηξ V)) w] at h
  refine SetLike.le_def.1 ?_ h
  rw [Submodule.map_iSup]
  refine iSup_le fun l' => ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hl' => ?_
  have hχ : evalDegree k x l'.toIntLinearMap = evalDegree k x χ + (a : k) := by
    have h' : ((l' x : ℤ) : k) = ((χ x + (a : ℤ) : ℤ) : k) := congrArg _ hl'
    simpa using h'
  refine le_trans ?_ (le_iSup₂ l'.toIntLinearMap hχ)
  rw [← hS.map_weight V l'.toIntLinearMap]
  rfl

omit [CharZero k] in
include hS hηξ in
/-- An endomorphism that goes to the zero vector is zero. -/
theorem eq_zero_of_differential_zero (h : ξ = 0) (A : C) : η.app A = 0 := by
  have := hS.isEquivalence
  let i := S.objObjPreimageIso A
  rw [← cancel_epi (F.map i.hom), η.naturality]
  suffices η.app (S.obj (S.objPreimage A)) = 0 by rw [this]; simp
  rw [← cancel_mono (β.hom.app (S.objPreimage A)), hηξ, h, map_zero, zero_comp]
  exact comp_zero

omit [CharZero k] in
include hS hηξ in
/-- A vector whose endomorphism commutes with `c` commutes with `e`. -/
theorem lie_eq_zero_of_comp_eq (hcomm : η ≫ c = c ≫ η) : ⁅ξ, e⁆ = 0 := by
  rw [← lie_skew, lie_eq_zero_of_commute F β η c
    (fun V v => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hηξ V)) v)
    (fun V v => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hS.map_endomorphism V)) v)
    hcomm, neg_zero]

omit [CharZero k] in
include hS hηξ in
/-- An endomorphism that goes to a vector is a derivation. -/
theorem isMonoidalDerivation_of_comp_eq : F.IsMonoidalDerivation η :=
  have := hS.isMonoidal
  have := hS.isEquivalence
  isMonoidalDerivation_of_differential F β η ξ
    fun V v => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hηξ V)) v

end Abstract

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {P : Pinning k H X} {Pd : Pinning k Hd (Module.Dual ℤ X)}
  {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [SymmetricCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Braided]
  {wt : ∀ A, (X →+ ℤ) → Submodule k ((ρ.cohomology P.toBorelTorus γ).obj A)}
  {c : ρ.cohomology P.toBorelTorus γ ⟶ ρ.cohomology P.toBorelTorus γ}
  {S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus} [S.Braided]
  {β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule}
  (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
    (fun A (l : Module.Dual ℤ X) => wt A l.toAddMonoidHom) c Pd.torus Pd.principalNilpotent S β)

omit [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum Hd)] in
include hS in
/-- A primitive class has an image in the Lie algebra. -/
theorem exists_isLieAlgebraImage [∀ A, Module.Finite k ((ρ.cohomology P.toBorelTorus γ).obj A)]
    {a : ℕ} {x : Paired.LevelClasses ρ a} (hx : Paired.IsPrimitiveClass ρ γ P.toBorelTorus x) :
    ∃ ξ, Paired.IsLieAlgebraImage ρ γ P.toBorelTorus S β x ξ := by
  have := hS.isMonoidal
  obtain ⟨-, η, hη, hder⟩ := hx
  obtain ⟨ξ, hξ, -⟩ := existsUnique_pointDerivation _ β η hder
  exact ⟨ξ, η, hη, fun V => ModuleCat.hom_ext (LinearMap.ext fun v => hξ V v)⟩

omit [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum Hd)] in
include hS in
/-- If the actions of classes of degree `a` move weights by `a` in the values at `2ρ`, their
images have degree `a`. -/
theorem mem_rhoEigenspace_of_isLieAlgebraImage
    (hdeg : ∀ (a : ℕ) (x : Paired.LevelClasses ρ a) η, Paired.IsActionOf ρ γ P.toBorelTorus x η →
      ∀ A l, ∀ v ∈ wt A l, (η.app A).hom v ∈
        ⨆ (l' : X →+ ℤ) (_ : l' P.twoRho = l P.twoRho + a), wt A l')
    {a : ℕ} {x : Paired.LevelClasses ρ a} {ξ : PointDerivation k Hd}
    (hx : Paired.IsLieAlgebraImage ρ γ P.toBorelTorus S β x ξ) :
    ξ ∈ rhoEigenspace Pd.torus (evalDegree k P.twoRho) (a : k) := by
  obtain ⟨η, hη, hηξ⟩ := hx
  exact mem_rhoEigenspace_of_app_mem (W := wt) hS η ξ hηξ _ a (hdeg a x η hη)

variable (hG : IsReductive k H) (hGd : IsReductive k Hd) (hdual : P.IsDual Pd)

omit [ConnectedSpace (PrimeSpectrum Hd)] in
omit [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum Hd)] in
include hS in
/-- **Primitive classes map into the centraliser of the principal nilpotent, injectively.** -/
theorem lieAlgebraImage_clauses
    (hdeg : ∀ (a : ℕ) (x : Paired.LevelClasses ρ a) η, Paired.IsActionOf ρ γ P.toBorelTorus x η →
      ∀ A l, ∀ v ∈ wt A l, (η.app A).hom v ∈
        ⨆ (l' : X →+ ℤ) (_ : l' P.twoRho = l P.twoRho + a), wt A l')
    (hcomm : ∀ (a : ℕ) (x : Paired.LevelClasses ρ a) η, Paired.IsActionOf ρ γ P.toBorelTorus x η →
      η ≫ c = c ≫ η)
    (hinj : ∀ (a : ℕ), ∀ x ∈ Paired.grassmannianCohomology ρ γ a,
      Paired.IsActionOf ρ γ P.toBorelTorus x 0 → x = 0) :
    (∀ (s : Finset ℕ) (x : ∀ a, Paired.LevelClasses ρ a) (ξ : ℕ → PointDerivation k Hd),
      (∀ a ∈ s, Paired.IsPrimitiveClass ρ γ P.toBorelTorus (x a) ∧
        Paired.IsLieAlgebraImage ρ γ P.toBorelTorus S β (x a) (ξ a)) →
      ∑ a ∈ s, ξ a = 0 → ∀ a ∈ s, x a = 0) ∧
    ∀ (s : Finset ℕ) (x : ∀ a, Paired.LevelClasses ρ a) (ξ : ℕ → PointDerivation k Hd),
      (∀ a ∈ s, Paired.IsPrimitiveClass ρ γ P.toBorelTorus (x a) ∧
        Paired.IsLieAlgebraImage ρ γ P.toBorelTorus S β (x a) (ξ a)) →
      ⁅∑ a ∈ s, ξ a, Pd.principalNilpotent⁆ = 0 := by
  refine ⟨fun s x ξ h h0 a ha => ?_, fun s x ξ h => ?_⟩
  · have hξ : ξ a = 0 := eq_zero_of_sum_rhoEigenspace _ _ s ξ
      (fun b hb => mem_rhoEigenspace_of_isLieAlgebraImage hS hdeg (h b hb).2) h0 a ha
    obtain ⟨η, hη, hηξ⟩ := (h a ha).2
    have h0η : η = 0 :=
      NatTrans.ext (funext fun A => eq_zero_of_differential_zero (W := wt) hS η (ξ a) hηξ hξ A)
    exact hinj a (x a) (h a ha).1.1 (h0η ▸ hη)
  · rw [sum_lie]
    refine Finset.sum_eq_zero fun a ha => ?_
    obtain ⟨η, hη, hηξ⟩ := (h a ha).2
    exact lie_eq_zero_of_comp_eq (W := wt) hS η (ξ a) hηξ (hcomm a _ η hη)

include hS hG hGd hdual in
/-- If every vector of the centraliser of a given degree is the image of a class of that degree,
every vector of the centraliser is a sum of images of primitive classes. -/
theorem exists_sum_isLieAlgebraImage
    (hsurj : ∀ (a : ℕ) (ξ : PointDerivation k Hd), ξ ∈ principalCentralizer Pd →
      ξ ∈ rhoEigenspace Pd.torus (evalDegree k P.twoRho) (a : k) →
      ∃ x ∈ Paired.grassmannianCohomology ρ γ a, Paired.IsLieAlgebraImage ρ γ
          P.toBorelTorus S β x ξ)
    {ζ : PointDerivation k Hd} (hζ : ⁅ζ, Pd.principalNilpotent⁆ = 0) :
    ∃ (s : Finset ℕ) (x : ∀ a, Paired.LevelClasses ρ a) (ξ : ℕ → PointDerivation k Hd),
      (∀ a ∈ s, Paired.IsPrimitiveClass ρ γ P.toBorelTorus (x a) ∧
        Paired.IsLieAlgebraImage ρ γ P.toBorelTorus S β (x a) (ξ a)) ∧ ζ = ∑ a ∈ s, ξ a := by
  classical
  obtain ⟨s, ξ, hξ, hsum⟩ := exists_sum_mem_principalCentralizer hG hGd hdual (ζ := ζ)
    (LinearMap.mem_ker.2 ((lie_skew _ _).symm.trans (by rw [hζ, neg_zero])))
  choose y hy hyξ using fun a : s => hsurj a (ξ a) (hξ a a.2).1 (hξ a a.2).2
  refine ⟨s, fun a => if ha : a ∈ s then y ⟨a, ha⟩ else 0, ξ, fun a ha => ?_, hsum⟩
  simp only [dif_pos ha]
  obtain ⟨η, hη, hηξ⟩ := hyξ ⟨a, ha⟩
  exact ⟨⟨hy ⟨a, ha⟩, η, hη, isMonoidalDerivation_of_comp_eq (W := wt) hS η (ξ a) hηξ⟩, η, hη, hηξ⟩

end SatakePackage.SatakeTheory

end
