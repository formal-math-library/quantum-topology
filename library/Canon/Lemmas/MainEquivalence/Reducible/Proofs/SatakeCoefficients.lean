import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.EqualFrames
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.OrbitRoots
import Canon.Lemmas.MainEquivalence.Torsors.MovedForms
import Canon.Lemmas.MainEquivalence.Torsors.Proofs.MovedAtlases

/-!
# Coefficients of the values of a representation

The coefficients of the values of a representation at a half-twisted crystal, for the bundles with a
given torus bundle, are the coefficients of the crystal for the torus bundle moved by the weight of
the representation at a point of the curve.

## Main result

* `SatakeTheory.MainEquivalence.exists_satakeAt_coefficient_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke MonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre TorusFrame
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.Prestack (QCoh)
open SatakeTheory.PointFibre (ratPoint)
open Multiplicative (ofAdd)

namespace CategoryTheory.Functor

/-- Functors that agree up to shifts have the same homology, in other degrees. -/
theorem nonempty_shift_iso {Z C D A : Type*} [Category* Z] [Category* C] [Category* D] [Category* A]
    [HasShift C ℤ] [HasShift D ℤ] {B B' : Z ⥤ C} {n n' : ℤ}
    (e : Nonempty (B ⋙ shiftFunctor C n ≅ B' ⋙ shiftFunctor C n')) (T : C ⥤ D) [T.CommShift ℤ]
    (F : D ⥤ A) [F.ShiftSequence ℤ] (a : ℤ) :
    Nonempty ((B ⋙ T) ⋙ F.shift a ≅ (B' ⋙ T) ⋙ F.shift (n' + (a - n))) := by
  have h (B : Z ⥤ C) (n a a' : ℤ) (ha : n + a = a') :
      (B ⋙ T) ⋙ F.shift a' ≅ (B ⋙ shiftFunctor C n) ⋙ T ⋙ F.shift a :=
    isoWhiskerLeft (B ⋙ T) (F.shiftIso n a a' ha).symm ≪≫
      isoWhiskerLeft B (isoWhiskerRight (T.commShiftIso n).symm (F.shift a))
  exact e.map fun e => h B n (a - n) a (by omega) ≪≫ isoWhiskerRight e (T ⋙ F.shift (a - n)) ≪≫
    (h B' n' (a - n) _ rfl).symm

end CategoryTheory.Functor

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {ι Y : Type u} [AddCommGroup Y] {D : CellDatum k H ι Λ Y}
  {L : StackLine (bunStack X P.ambientGroup)} {F : SchemeTorsor P.torusGroup X}

/-- An atlas for the torus bundle with the same point of the torus. -/
theorem GluedAtlas.exists_of_point_eq {w : TorusFrame F} {g : Multiplicative Λ →* w.curve.A}
    (hg : g = w.point) {n : ℕ} {i : Fin n → ι} {f : Fin n → w.curve.A}
    (h : (ofPoint P w.cover g).IsSpanning D i f) (A : (ofPoint P w.cover g).GluedAtlas D i f L) :
    w.IsSpanning D i f ∧ ∃ A' : w.GluedAtlas D i f L, ∀ l, A'.coefficient l = A.coefficient l := by
  subst hg
  exact ⟨⟨h.1, h.2⟩, GluedAtlas.exists_coefficient_eq (w := ofPoint P w.cover w.point)
    (h₀ := w.sect₀_proj) (h₁ := w.sect₁_proj) (h := w.transition) A⟩

end LanglandsStatement.TorusFrame

namespace SatakeTheory.MainEquivalence

/-- **Coefficients of the values of a representation** on the bundles with a given torus bundle are
those of the crystal for the moved torus bundle, in other degrees. -/
theorem exists_satakeAt_coefficient_iso {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (hG : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : Pinning k H Λ} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    (hGd : IsReductive k Hd) [ConnectedSpace (PrimeSpectrum Hd)]
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
    {hχ : IsDetRatio χ} {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (ha : IsColourValue hS.1 hG' a) {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
    (ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t)
    {ι : Type u} [Fintype ι] (D : CellDatum k H ι Λ (Λ →+ ℤ)) (b : D.P.Base)
    (R : RootDecomposition P.torus D.P) (hDt : D.torus = P.torus) (hDr : D.root = R.rootCurve)
    (hDl : ∀ x l, D.P.toLinearMap x l = l x) (hDp : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    (hDb : P.HasBasedRootDatum D.P b) (O : RepresentationSheaf X η) {κ : Λ →+ ℤ}
    (hκ : P.IsDominant κ) (hO : IsOppositeWeight S P D (x ⟨0⟩) O.1 κ)
    {F : SchemeTorsor P.toBorelTorus.torusGroup X} {w : TorusFrame F} {τ : w.curve.Aˣ}
    {l : ι → Module.Dual k w.curve.A} (hτ : IsChartCoordinate w.cover t τ)
    (hl : ∀ j, w.coboundaries (D.P.root j) ≤ LinearMap.ker (l j))
    (hl₁ : ∀ j, l j ≠ 0 ↔ j ∈ b.support)
    (hlx : ∀ i : b.support, l i (w.point (ofAdd (D.P.root i)) * (τ⁻¹ : w.curve.Aˣ)) = 1) :
    ∃ (n : ℕ) (i : Fin n → ι) (f : Fin n → w.curve.A) (_ : w.IsSpanning D i f)
      (A : w.GluedAtlas D i f L) (n' : ℕ) (i' : Fin n' → ι) (f' : Fin n' → w.curve.A)
      (_ : (ofPoint P.toBorelTorus w.cover (movePoint w.point τ κ)).IsSpanning D i' f')
      (A' : (ofPoint P.toBorelTorus w.cover (movePoint w.point τ κ)).GluedAtlas D i' f' L),
      ∀ a₀ : ℤ, ∃ a₁ : ℤ, Nonempty ((satakeAt η a x O ⋙ A.coefficient l) ⋙
        DerivedCategory.homologyFunctor _ a₀ ≅
          A'.coefficient l ⋙ DerivedCategory.homologyFunctor _ a₁) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hκ' (i : b.support) : 0 ≤ κ (D.P.root i) :=
    hκ _ (show D.P.root i ∈ P.simpleRoots from
      hDb.image_support ▸ Set.mem_image_of_mem _ i.2).1
  refine (exists_stages (L := L) (C := w.cover) (γ := w.point) hG hDt hDl hDp hDb ht hτ hl hl₁
    hlx).elim fun E h => h.elim fun _ h => h.elim fun c₀ h => h.elim fun ψ h => ?_
  refine (exists_orbitCoefficient_iso hG hGd hdual hη hS ha ht D b R hDt hDr hDl hDp hDb O hκ hO
    c₀).elim fun c e => e.elim fun _ e => e.elim fun c' e => e.elim fun _ e => ?_
  refine (h 0 (fun _ => le_rfl) c inferInstance).elim fun n h₀ => h₀.elim fun i h₀ => h₀.elim
    fun f h₀ => h₀.elim fun A h₀ => ?_
  refine (h κ hκ' c' inferInstance).elim fun n' h₁ => h₁.elim fun i' h₁ => h₁.elim
    fun f' h₁ => h₁.elim fun A' h₁ => ?_
  refine (GluedAtlas.exists_of_point_eq (movePoint_zero w.point τ) h₀.1 A).elim fun hw h₂ =>
    h₂.elim fun A₀ hA₀ => ?_
  refine ⟨n, i, f, hw, A₀, n', i', f', h₁.1, A', fun a₀ =>
    ⟨(Nat.card (D.OrbitIndex b b.height κ) : ℤ) + (a₀ - Nat.card (D.OrbitIndex b b.height 0)), ?_⟩⟩
  refine (Functor.nonempty_shift_iso (B := satakeAt η a x O ⋙ c.coefficient _)
    (B' := c'.coefficient _) e (Joint.exponentialTwist (k := k) ψ ⋙ Joint.directImage
      (Algebra.ofId k E.algebra)) (DerivedCategory.homologyFunctor _ 0) a₀).elim fun e => ?_
  exact h₀.2.elim fun j => h₁.2.map fun j' =>
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (satakeAt η a x O) (eqToIso (hA₀ l) ≪≫ j))
      (DerivedCategory.homologyFunctor _ a₀) ≪≫ e ≪≫
        Functor.isoWhiskerRight j'.symm (DerivedCategory.homologyFunctor _ _)

end SatakeTheory.MainEquivalence

end
