import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CollidingSteps
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.DiscLabels
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.StepPoints
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ValuesAlong

/-!
# Values at the steps of a modification

A modification of a framed bundle at disjoint points by unipotent loops over a polynomial ring has a
step at each point.  It is a point of the affine Grassmannian, at which the product of a sheaf on
the curve with the crystal of a kernel has the value of the kernel.

## Main results

* `SatakeTheory.MainEquivalence.CollidingSteps.exists_openPoint`: the steps are points of the affine
  Grassmannian.
* `SatakeTheory.MainEquivalence.CollidingSteps.exists_pullbackClass_member`: the value at a step.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral SSet
open SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow SatakeTheory.OneLabel
open SatakeTheory.LocalHecke SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (ofFunctor deRhamMap)
open DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass)
open LanglandsStatement.FactorisationOperation (identity)
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence.CollidingSteps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (hH : IsReductive k H) {n s r : ℕ}
  {e : Fin (n + 1) → Fin s} {q : Fin (n + 1) → Fin (r + 1)} {hq : Function.Surjective q}
  {B : BunPoint X (hopfGroup k H)} {G : ULift.{u} (Fin (r + 1)) → FramedPoint B}
  (hB : AreApart fun j => (G j).point) {A : CommAlgCat.{u} k}
  {M : Modification A (fun j => (G j).point) B.torsor} {c : (labelsActionFibre L e).obj}
  (K : CollidingSteps hL hq ((labelsChainDisc hL hG e).obj c))
  {φ : A ⟶ (labelsActionFibre L e).p.obj c}
  (hc : HasModification ((labelsModification L e).obj c) M φ)
  (hp : ∀ i, ((labelsModification L e).obj c).points ⟨i⟩ =
    testHom (CommAlgCat.ofHom M.map ≫ φ) ≫ (G ⟨q i⟩).point)

include hH hB hc hp

/-- **The steps of a modification** are points of the affine Grassmannian with its classes. -/
theorem exists_openPoint (j : Fin (r + 1)) {g : (torsorGrassmannian (hopfGroup k H)).obj A}
    (hg : (G ⟨j⟩).HasClass M g) :
    ∃ (b : (openGrassmannian H (G ⟨j⟩).chart).obj)
      (m : (localTransport hL (aloneStep r j)).obj (K.member j) ⟶ openPointChain hL b)
      (ψ : A ⟶ (openGrassmannian H (G ⟨j⟩).chart).p.obj b)
      (h : (labelsActionFibre L e).p.obj c = (localFibre hL (identity (heckeColour.{u} 0))).p.obj
        ((localTransport hL (aloneStep r j)).obj (K.member j))),
        φ ≫ eqToHom h ≫ (localFibre hL (identity (heckeColour.{u} 0))).p.map m = ψ ∧
          IsIso ((localFibre hL (identity (heckeColour.{u} 0))).p.map m) ∧
          (∀ l, b.obj.obj.point.chain.points l =
            testHom (CommAlgCat.ofHom M.map ≫ ψ) ≫ (G ⟨j⟩).point) ∧
          (movingClass (G ⟨j⟩).isAffineOpen (G ⟨j⟩).isCoordinate).cls b =
            (torsorGrassmannian (hopfGroup k H)).map ψ g := by
  obtain ⟨i, rfl⟩ := hq j
  have h {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ) (a : (localFibre hL ρ).obj) :
      ∃ m : a.1 ⟶ ((localTransport hL o).obj a).1,
        IsMapOver (RootedChainPoint.toBase k H X) o m :=
    ⟨_, isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) o a⟩
  obtain ⟨m₁, h₁⟩ := h (toOutputPart (identifyApart hq)) K.whole
  obtain ⟨m₃, h₃⟩ := h (LocalHecke.toStep r (q i)) K.apart
  obtain ⟨m₅, h₅⟩ := h (aloneStep r (q i)) (K.member (q i))
  exact exists_openPoint_of_hasModification hL hG hH hB i hg hc hp K.isMapOver_toChain h₁
    K.isMapOver_join h₃ (K.isMapOver_toStep (q i)) h₅

variable [Algebra.FinitePresentation k H] (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ)
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  (C : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)
  {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))} {V : ρ.SatakeCategory P}
  (hJ : HasWindowsOf hL hH 𝒜 F hρ C J V) {ι Λ' Y : Type*} [AddCommGroup Λ'] [AddCommGroup Y]
  {D : CellDatum k H ι Λ' Y} {S : CommAlgCat.{u} k} [Algebra.Smooth k S] [IsDomain S]
  {σ : Type u} [Finite σ]
  (ε : CommAlgCat.of k (MvPolynomial σ S) ≅ (labelsActionFibre L e).p.obj c)
  {p : B.algebra ⟶ S} {i : S ⟶ (labelsActionFibre L e).p.obj c}
  (hi : CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _) ≫ ε.hom = i)
  (hp' : CommAlgCat.ofHom M.map ≫ φ = p ≫ i) {j : Fin (r + 1)} {g : LoopGroup k H B.algebra}
  {u : ι → LaurentSeries A} (hM : (G ⟨j⟩).HasClass M (loopTorsorClass k H A
    ((pointsMap k H (mapCoeffAlgHom M.map) g)⁻¹ * (D.lpos.map fun i => D.x i (u i)).prod)))

include hJ hi hp' hM

/-- **The value at a step** of a modification over polynomial rings. -/
theorem exists_pullbackClass_member (l : SheafClasses (CrystalPoint.schemePrestack X).deRham) :
    ∃ (S' : CommAlgCat.{u} k) (_ : Algebra.Smooth k S') (_ : IsDomain S') (p' : S ⟶ S')
      (_ : Function.Injective p'.hom), ∀ {R : CommAlgCat.{u} k}
        (χ : (labelsActionFibre L e).p.obj c ⟶ R) {f : S' ⟶ R} {ω : A ⟶ R} {ω' : B.algebra ⟶ R}
        (_ : φ ≫ χ = ω) (_ : CommAlgCat.ofHom M.map ≫ ω = ω') (_ : i ≫ χ = p' ≫ f),
          pullbackClass (deRhamMap ((pointsAlong (K.member j) (eqToHom ((K.obj_member j).trans
            ((labelsChainDisc hL hG e).w_obj c)) ≫ χ)).comp (localTransport hL (aloneStep r j))))
              (pullbackClass (deRhamMap (stepPoint hL)) l * sheafClass J.as.as) =
            pullbackClass (deRhamMap (pointsAlong (Z := CrystalPoint.schemePrestack X)
              ⟨B.algebra, (G ⟨j⟩).point⟩ ω')) l *
            (toSkeleton ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
              ⟨_, ![pointsMap k H (mapCoeffAlgHom ω'.hom) g, pointsMap k H (mapCoeffAlgHom ω.hom)
                  (D.lpos.map fun i => D.x i (u i)).prod]⟩))).obj (satakeKernel C V)) :
              SheafClasses (ofFunctor (coyoneda.obj (op R))).deRham) := by
  obtain ⟨b, μ, ψ, h, hψ, hμ, hx, hb⟩ := K.exists_openPoint hL hG hH hB hc hp j hM
  let U := localFibre hL (identity (heckeColour.{u} 0))
  obtain ⟨θ, hθ, hθ'⟩ : ∃ θ : (labelsActionFibre L e).p.obj c ⟶
      (openGrassmannian H (G ⟨j⟩).chart).p.obj b, eqToHom h ≫ U.p.map μ = θ ∧ IsIso θ :=
    ⟨_, rfl, inferInstanceAs (IsIso (eqToHom h ≫ U.p.map μ))⟩
  have hψ : φ ≫ θ = ψ := (congrArg (φ ≫ ·) hθ.symm).trans hψ
  obtain ⟨S', _, _, p', hp'', hS⟩ := exists_pullbackClass_openPoint hL hH 𝒜 F hρ C hJ
    (G ⟨j⟩).isAffineOpen (G ⟨j⟩).isCoordinate ε hi hp' hψ hx hb l
  refine ⟨S', inferInstance, inferInstance, p', hp'', fun {R} χ {f ω ω'} hω hω' hf => ?_⟩
  have h₂ := (K.obj_member j).trans ((labelsChainDisc hL hG e).w_obj c)
  have hμ' : U.p.IsHomLift (eqToHom h₂ ≫ θ) μ := by
    rw [← hθ]
    exact (IsHomLift.lift_eqToHom_comp_iff ..).2 ((IsHomLift.lift_eqToHom_comp_iff ..).2 (.map μ))
  obtain ⟨χ', hχ⟩ : ∃ χ' : (openGrassmannian H (G ⟨j⟩).chart).p.obj b ⟶ R, θ ≫ χ' = χ :=
    ⟨inv θ ≫ χ, IsIso.hom_inv_id_assoc θ χ⟩
  obtain ⟨α⟩ := nonempty_pointsAlong_natTrans (G := localTransport hL (aloneStep r j)) (G' := .id _)
    (a := K.member j) (b := openPointChain hL b) (m := μ) (f := eqToHom h₂ ≫ χ) (f' := χ') hμ'
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hχ))
  refine (DFunLike.congr_fun (Tori.pullbackClass_eq_of_natTrans α) _).trans
    (hS χ' (f := f) ?_ hω' ?_)
  · rw [← hψ, Category.assoc, hχ, hω]
  · rw [hχ, hf]

end SatakeTheory.MainEquivalence.CollidingSteps

end
