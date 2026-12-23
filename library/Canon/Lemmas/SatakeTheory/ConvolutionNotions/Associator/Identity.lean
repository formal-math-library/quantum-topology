import Canon.Lemmas.CategoryTheory.Linear.ScalarEndomorphisms
import Canon.Lemmas.CategoryTheory.Monoidal.LevelTensorator.Semisimple
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.Associator.Correspondence
import Canon.Lemmas.Semisimple.SimpleFamily

/-!
# Convolution is unique

For a connected reductive group, whose Satake category is semisimple, the identity is a monoidal
functor from each monoidal structure with a convolution pairing to each other.

## Main results

* `LanglandsSatake.monoidalLinear_of_isConvolutionPairing`: convolution is linear.
* `LanglandsSatake.bijective_algebraMap_end_of_isDeltaAtBasePoint`: scalar endomorphisms.
* `LanglandsSatake.nonempty_monoidal_id`: convolution is unique.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open Window

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient smooth_graphAmbient
  smooth_graphAmbient_prod _root_.LanglandsSatake.smooth_rationalPoint

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {ρ : MatrixRealisation k H}
  {P : HopfAlgebra.BorelTorus k H X}

include hG

/-- The tensor product of a monoidal structure with a convolution pairing is linear. -/
theorem monoidalLinear_of_isConvolutionPairing [MonoidalCategory (ρ.SatakeCategory P)]
    {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
    (h : IsConvolutionPairing ρ P ψ) : ∃ _ : MonoidalPreadditive (ρ.SatakeCategory P),
      MonoidalLinear k (ρ.SatakeCategory P) := by
  obtain ⟨U⟩ := SatakePackage.SatakeTheory.nonempty_universal_graph hG ρ P
    SatakePackage.SatakeTheory.isPentagon_smoothAssociatorSystem
  obtain ⟨R, -⟩ := exists_productLifts_memberFunctor U h
  have := fun a b c => tensor_additive_graphClassCategory U a b c
  have := fun a b c Y => tensor_obj_additive_graphClassCategory U a b c Y
  have := fun a b c => tensor_linear_graphClassCategory U a b c
  have := fun a b c Y => tensor_obj_linear_graphClassCategory U a b c Y
  have hL := fun a b (hab : a ≤ b) => fullyFaithfulMemberFunctor ρ P hab
  have h₁ {A B B' : ρ.SatakeCategory P} (f g : B ⟶ B') : A ◁ (f + g) = A ◁ f + A ◁ g := by
    simpa only [id_tensorHom] using R.tensorHom_add_right hL (𝟙 A) f g
  have h₂ {A B B' : ρ.SatakeCategory P} (f g : B ⟶ B') : (f + g) ▷ A = f ▷ A + g ▷ A := by
    simpa only [tensorHom_id] using R.tensorHom_add_left hL f g (𝟙 A)
  have : MonoidalPreadditive (ρ.SatakeCategory P) :=
    { whiskerLeft_zero := fun {A B B'} => by simpa using h₁ (A := A) (0 : B ⟶ B') 0
      zero_whiskerRight := fun {A B B'} => by simpa using h₂ (A := A) (0 : B ⟶ B') 0
      whiskerLeft_add := h₁
      add_whiskerRight := h₂ }
  refine ⟨this, ⟨fun A B B' r f => ?_, fun r B B' f A => ?_⟩⟩
  · simpa only [id_tensorHom] using R.tensorHom_smul_right hL r (𝟙 A) f
  · simpa only [tensorHom_id] using R.tensorHom_smul_left hL r f (𝟙 A)

omit [ConnectedSpace (PrimeSpectrum H)] hG in
/-- The endomorphisms of the delta object at the base point are the scalars. -/
theorem bijective_algebraMap_end_of_isDeltaAtBasePoint {A : ρ.SatakeCategory P}
    (hA : IsDeltaAtBasePoint ρ P A) : Function.Bijective (algebraMap k (End A)) := by
  obtain ⟨n, h⟩ := hA
  let b := max n (satakeLevel ρ P A)
  obtain ⟨e⟩ := h b (le_max_left _ _)
  have := isClosedImmersion_loopPoint_one ρ b
  have hpt {Y : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [AlgebraicGeometry.Smooth Y.hom]
      (hY : Y = Point.point k) : Function.Bijective (algebraMap k (End (structureModule Y))) := by
    subst hY
    have : Nontrivial (End (structureModule (Point.point k))) :=
      ⟨⟨𝟙 _, 0, fun h => one_ne_zero (α := k) (Point.algebraMap_top_bijective.1 (by
        rw [map_one, map_zero]
        exact congrArg Point.sectionOfHom h))⟩⟩
    refine ⟨(algebraMap k _).injective, fun g => ?_⟩
    obtain ⟨r, hr⟩ := Point.exists_eq_smul_id g
    exact ⟨r, (Algebra.algebraMap_eq_smul_one r).trans hr.symm⟩
  let G := pushforwardDModule (ρ.loopPoint (K := k) b 1)
  have : G.Faithful := ⟨fun {M N} _ _ h => (bijective_map_pushforwardDModule _ M N).1 h⟩
  have : G.Full := ⟨fun {M N} => (bijective_map_pushforwardDModule _ M N).2⟩
  have hG := Functor.FullyFaithful.ofFullyFaithful G
  have h₁ := (e.bijective_algebraMap_end_iff (k := k)).2 ((hG.bijective_algebraMap_end_iff _).2
    (hpt (by rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, AlgebraicGeometry.Spec.map_id])))
  let A' : ObjectProperty.FullSubcategory fun B => satakeLevel ρ P B ≤ b - 0 :=
    ⟨A, le_max_right _ _⟩
  exact ((ObjectProperty.fullyFaithfulι _).bijective_algebraMap_end_iff A').2
    (((fullyFaithfulMemberFunctor ρ P (Nat.zero_le b)).bijective_algebraMap_end_iff A').1
      (((ObjectProperty.fullyFaithfulι _).bijective_algebraMap_end_iff _).1 h₁))

/-- **Convolution is unique.**  The identity is a monoidal functor between two monoidal structures
with convolution pairings. -/
theorem nonempty_monoidal_id [IsSemisimpleCategory (ρ.SatakeCategory P)]
    {M M' : MonoidalCategory (ρ.SatakeCategory P)} (hM : IsDeltaAtBasePoint ρ P M.tensorUnit)
    {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (M.tensorObj A B).obj c)))
          (liftPair ρ P A B a b c) n}
    {ψ' : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (M'.tensorObj A B).obj c)))
          (liftPair ρ P A B a b c) n}
    (h : letI := M; IsConvolutionPairing ρ P ψ) (h' : letI := M'; IsConvolutionPairing ρ P ψ') :
    Nonempty (@Functor.Monoidal _ _ M _ _ M' (𝟭 (ρ.SatakeCategory P))) := by
  obtain ⟨i, hi, hα⟩ := exists_comparison_of_isConvolutionPairing hG h h'
  obtain ⟨_, _⟩ := monoidalLinear_of_isConvolutionPairing hG h'
  have := fun A => finite_hom_satakeCategory (ρ := ρ) (P := P) hG A A
  obtain ⟨_, S, oS, bS, dS⟩ :=
    IsPresemisimple.exists_homOrthogonal_family k (C := ρ.SatakeCategory P)
  exact @LevelTensorator.nonempty_monoidal _ _ _ _ _ _ _ _ _ S M M'
    (@LevelTensorator.mk _ _ M _ _ M' _ i hi hα)
    ((M'.rightUnitor _).symm ≪≫ (i M.tensorUnit M'.tensorUnit 0 0 0).symm ≪≫ M.leftUnitor _)
    k _ _ _ _ oS bS (bijective_algebraMap_end_of_isDeltaAtBasePoint hM) dS

end SatakePackage.LanglandsSatake

end
