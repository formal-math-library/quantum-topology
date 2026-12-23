import Canon.RingTheory.Perfectoid.SmallAlgebra
import Canon.RingTheory.Perfectoid.Integral
import Canon.RingTheory.Koszul.Endomorphism
import Canon.AlgebraicGeometry.FarguesFontaine.Ainf
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Continuous


open CategoryTheory Limits Pretriangulated
open scoped TensorProduct

universe w u v

noncomputable section

def CochainComplex.eta {C : Type*} [Category C] [Preadditive C] [HasPullbacks C] {α : Type*}
    [AddRightCancelSemigroup α] [One α] [DecidableEq α] (D : CochainComplex C α)
    (f : CatCenter C) (hf : ∀ i, Mono (f.app (D.X i))) : CochainComplex C α :=
  CochainComplex.of (fun i => pullback (D.d i (i + 1)) (f.app (D.X (i + 1))))
    (fun i => pullback.lift (pullback.snd _ _) 0 (by
      have h := f.naturality (D.d (i + 1) (i + 1 + 1))
      have := hf (i + 1 + 1)
      rw [zero_comp, ← cancel_mono (f.app (D.X (i + 1 + 1))), zero_comp, Category.assoc]
      erw [h]
      rw [← Category.assoc, ← pullback.condition, Category.assoc, D.d_comp_d, comp_zero]))
    fun i => by
      apply pullback.hom_ext
      · simp only [Category.assoc, zero_comp]
        erw [pullback.lift_fst, pullback.lift_snd]
      · simp only [Category.assoc, zero_comp]
        erw [pullback.lift_snd, comp_zero]

def DerivedCategory.IsLEta {C : Type*} [Category C] [Abelian C] [HasDerivedCategory.{w} C]
    (f : CatCenter C) (K L : DerivedCategory C) : Prop :=
  ∃ (D : CochainComplex C ℤ) (hD : ∀ i, Mono (f.app (D.X i))),
    Nonempty (Q.obj D ≅ K) ∧ Nonempty (Q.obj (D.eta f hD) ≅ L)

def Algebra.IsSmall (p : ℕ) (O : Type u) (R : Type v) [CommRing O] [CommRing R] [Algebra O R] :
    Prop :=
  IsAdicComplete (Ideal.span {(p : O)}) R ∧
    ∃ (d : ℕ) (t : Fin d → Rˣ), ∀ n, (TorusAlgebra.chartModPow p O t n).Etale

section AOmega

variable {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  {Cp Cz : Type u} [SmallCategory Cp] [SmallCategory Cz] {J : GrothendieckTopology Cp}
  {K : GrothendieckTopology Cz} (ν : Cz ⥤ Cp) [ν.IsContinuous K J]
  [HasSheafify J (ModuleCat.{u} (Ainf O p))] [HasSheafify K (ModuleCat.{u} (Ainf O p))]
  [HasDerivedCategory.{w} (Sheaf J (ModuleCat.{u} (Ainf O p)))]
  [HasDerivedCategory.{w} (Sheaf K (ModuleCat.{u} (Ainf O p)))]
  [EnoughInjectives (Sheaf J (ModuleCat.{u} (Ainf O p)))]
  [(ν.sheafPushforwardContinuous (ModuleCat.{u} (Ainf O p)) K J).Additive]

def IsAOmega (ε : PreTilt O p) (𝔸 : Sheaf J (ModuleCat.{u} (Ainf O p)))
    (L : DerivedCategory (Sheaf K (ModuleCat.{u} (Ainf O p)))) : Prop :=
  DerivedCategory.IsLEta (Linear.toCatCenter (Ainf O p) _ (Ainf.mu ε))
    (DerivedCategory.Plus.ι.obj ((ν.sheafPushforwardContinuous _ K J).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj 𝔸))) L

variable (K) in
def IsRGammaAinf [HasDerivedCategory.{w} (ModuleCat.{u} (Ainf O p))]
    [EnoughInjectives (Sheaf K (ModuleCat.{u} (Ainf O p)))]
    [(sheafToPresheaf K (ModuleCat.{u} (Ainf O p)) ⋙
      (lim : (Czᵒᵖ ⥤ ModuleCat.{u} (Ainf O p)) ⥤ _)).Additive]
    (ε : PreTilt O p) (𝔸 : Sheaf J (ModuleCat.{u} (Ainf O p)))
    (M : DerivedCategory.Plus (ModuleCat.{u} (Ainf O p))) : Prop :=
  ∃ L : DerivedCategory.Plus (Sheaf K (ModuleCat.{u} (Ainf O p))),
    IsAOmega ν ε 𝔸 (DerivedCategory.Plus.ι.obj L) ∧
      Nonempty ((sheafToPresheaf K _ ⋙ lim).rightDerivedFunctorPlus.obj L ≅ M)

def IsWrOmegaTilde (ε : PreTilt O p) (𝔸 : Sheaf J (ModuleCat.{u} (Ainf O p)))
    (T : Ainf.ThetaFamily O p) (r : ℕ) (L' : DerivedCategory (Sheaf K (ModuleCat.{u} (Ainf O p)))) :
    Prop :=
  ∃ (L : DerivedCategory (Sheaf K (ModuleCat.{u} (Ainf O p)))) (x : Ainf O p) (g : L ⟶ L')
    (h : L' ⟶ L⟦(1 : ℤ)⟧), IsAOmega ν ε 𝔸 L ∧ Function.Surjective (T.thetaTilde r) ∧
      RingHom.ker (T.thetaTilde r) = Ideal.span {x} ∧ IsSMulRegular (Ainf O p) x ∧
      Triangle.mk (x • 𝟙 L) g h ∈ distTriang _

end AOmega

def TorusAlgebra.qShift {A : Type u} [CommRing A] {σ : Type v} [DecidableEq σ] (q : Aˣ) (i : σ) :
    TorusAlgebra A σ →ₐ[A] TorusAlgebra A σ :=
  lift fun j => (if j = i then Units.map (algebraMap A (TorusAlgebra A σ) : A →* _) q else 1) *
    (AddMonoidAlgebra.of A (σ →₀ ℤ)).toHomUnits (Multiplicative.ofAdd (Finsupp.single j 1))

structure QDeRhamFrame (A : Type u) [CommRing A] (q : Aˣ) (d : ℕ) where
  carrier : Type u
  [commRing : CommRing carrier]
  [algebra : Algebra A carrier]
  coord : Fin d → carrierˣ
  gamma : Fin d → carrier ≃ₐ[A] carrier
  gamma_chart : ∀ i, (gamma i : carrier →ₐ[A] carrier).comp (TorusAlgebra.lift coord) =
    (TorusAlgebra.lift coord).comp (TorusAlgebra.qShift q i)
  gamma_comm : ∀ i j x, gamma i (gamma j x) = gamma j (gamma i x)
  regular : IsSMulRegular carrier ((q : A) - 1)
  qDeriv : Fin d → Module.End A carrier
  qDeriv_spec : ∀ i x, ((q : A) - 1) • ((coord i : carrier) * qDeriv i x) = gamma i x - x
  qDeriv_comm : ∀ i j, Commute (qDeriv i) (qDeriv j)

attribute [instance] QDeRhamFrame.commRing QDeRhamFrame.algebra

structure QDeRhamFrame.IsLift {A : Type u} [CommRing A] {q : Aˣ} {d : ℕ}
    (F : QDeRhamFrame A q d) (p : ℕ) (O : Type v) [CommRing O] [Algebra A O] (R : Type w)
    [CommRing R] [Algebra O R] (t : Fin d → Rˣ) : Prop where
  algebraMap_q : algebraMap A O q = 1
  isAdicComplete : IsAdicComplete (Ideal.span {(p : A), (q : A) - 1}) F.carrier
  etale : ∀ n, (TorusAlgebra.lift (A := A ⧸ Ideal.span {(p : A), (q : A) - 1} ^ n)
    fun i => Units.map (Algebra.TensorProduct.includeRight :
    F.carrier →ₐ[A] (A ⧸ Ideal.span {(p : A), (q : A) - 1} ^ n) ⊗[A] F.carrier).toMonoidHom
      (F.coord i)).toRingHom.Etale
  exists_equiv : ∃ e : O ⊗[A] F.carrier ≃ₐ[O] R,
    ∀ i, e (1 ⊗ₜ[A] (F.coord i : F.carrier)) = t i

def QDeRhamFrame.complex {A : Type u} [CommRing A] {q : Aˣ} {d : ℕ} (F : QDeRhamFrame A q d) :
    CochainComplex (ModuleCat.{u} A) ℕ :=
  CochainComplex.of (fun i => ModuleCat.of A (⋀[A]^i (Fin d → A) ⊗[A] F.carrier))
    (fun i => ModuleCat.ofHom (Module.End.koszulDifferential F.qDeriv i))
    fun i => ModuleCat.hom_ext
      (Module.End.koszulDifferential_comp_koszulDifferential F.qDeriv F.qDeriv_comm i)

end
