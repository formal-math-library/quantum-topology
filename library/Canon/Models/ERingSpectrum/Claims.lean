import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum.Spectrum
import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum

noncomputable section

universe u

namespace ERingSpectrum

open CategoryTheory Opposite TopPair TensorProduct

variable {A B : MultiplicativeCohomologyTheory.{u}}

def BasisStatement (A : MultiplicativeCohomologyTheory.{u}) : Prop :=
  TopologicalSpace.IsTopologicalBasis (Set.range fun f => (basicOpen A f : Set (Spec A))) ∧
    basicOpen A 1 = ⊤ ∧ ∀ f g, basicOpen A (f * g) = basicOpen A f ⊓ basicOpen A g

def InvertsOfIsLocalizationStatement (ι : A ⟶ B) (f : A.coeff 0) : Prop :=
  IsLocalization ι f → InvertsPi0 ι f

def LocalizationPi0UniqueStatement (A : MultiplicativeCohomologyTheory.{u}) (f : A.coeff 0) :
    Prop :=
  ∀ L L' : Localization A f, ∃ e : L.obj.coeff 0 ≃+* L'.obj.coeff 0,
    e.toRingHom.comp (pi0Map L.map) = pi0Map L'.map

def FlatIdCompStatement (A : MultiplicativeCohomologyTheory.{u}) : Prop :=
  HomIsFlat (𝟙 A) ∧ ∀ {B C : MultiplicativeCohomologyTheory.{u}} (φ : A ⟶ B) (ψ : B ⟶ C),
    HomIsFlat φ → HomIsFlat ψ → HomIsFlat (φ ≫ ψ)

def CoverSpecStatement (A : MultiplicativeCohomologyTheory.{u}) (C : CoverMap A) : Prop :=
  ∃ e : Spec C.cover ≃ₜ Spec A, ∀ f : C.cover.coeff 0,
    e ⁻¹' (basicOpen A (pi0Map C.map f) : Set (Spec A)) = basicOpen C.cover f

def TensorCompStatement {A B C : MultiplicativeCohomologyTheory.{u}} (φ : A ⟶ B) (ψ : B ⟶ C) :
    Prop :=
  HomIsFlat φ → HomIsFlat ψ → ∀ n : ℤ,
    ∃ e : A.self.coeff n ⊗[A.coeff 0] (restrict (φ ≫ ψ)).coeff 0 ≃ₗ[A.coeff 0]
        (restrict (φ ≫ ψ)).coeff n,
      ∀ (a : A.self.coeff n) (x : (restrict (φ ≫ ψ)).coeff 0),
        e (a ⊗ₜ x) = (restrict (φ ≫ ψ)).smul _ (add_zero n) a x

def zerothHomotopyEquivQuot (X : Type u) [TopologicalSpace X] :
    ZerothHomotopy X ≃ Quot (fun g h : C(PUnit.{u + 1}, X) => g.Homotopic h) where
  toFun := Quotient.lift (s := pathSetoid X) (fun x => Quot.mk _ (ContinuousMap.const _ x))
    fun _ _ ⟨γ⟩ => Quot.sound
      ⟨{ toFun := fun p => γ p.1
         continuous_toFun := γ.continuous.comp continuous_fst
         map_zero_left := fun _ => γ.source
         map_one_left := fun _ => γ.target }⟩
  invFun := Quot.lift (fun g => ZerothHomotopy.mk (g PUnit.unit))
    fun _ _ ⟨H⟩ => Quotient.sound (s := pathSetoid X)
      ⟨{ toFun := fun t => H (t, PUnit.unit)
         continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
         source' := H.apply_zero _
         target' := H.apply_one _ }⟩
  left_inv q := Quotient.inductionOn (s := pathSetoid X) q fun _ => rfl
  right_inv q := Quot.inductionOn q fun _ => rfl

theorem hasCWHomotopyType_point : (TopCat.of PUnit.{u + 1}).HasCWHomotopyType :=
  ⟨PUnit, inferInstance, inferInstance, ⟨Topology.CWComplex.ofDiscreteTopology⟩,
    ⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩

def LocalizationPiUniqueStatement (A : MultiplicativeCohomologyTheory.{u}) (f : A.coeff 0) :
    Prop :=
  ∀ (L L' : Localization A f) (n : ℤ),
    ∃ e : (restrict L.map).coeff n ≃ₗ[A.coeff 0] (restrict L'.map).coeff n,
      e.toLinearMap ∘ₗ piMap L.map n = piMap L'.map n

end ERingSpectrum
