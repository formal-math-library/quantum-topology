import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.SectionMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.Proofs.FreeInverseImage
import Canon.Lemmas.SatakeTheory.MainEquivalence.InjectiveTorsion.FrameCoordinates
import Canon.Lemmas.SatakeTheory.MainEquivalence.InjectiveTorsion.InverseImageForms

/-!
# Direct images from a framed chart

Let the derivations of a smooth algebra `C` over `W` be spanned by a Lie algebra that acts on frames
and preserves a smooth algebra `A` in `C`. Then there are no extensions of the inverse image of the
free module over the operators of `W` by that of the torsion of an injective module over those of
`A`, in degrees greater than the dimension of a complement of a nilpotent ideal.

## Main results

* `SatakeTheory.MainEquivalence.subsingleton_hom_of_coordinates`: derivations with coordinates.
* `SatakeTheory.MainEquivalence.subsingleton_hom_of_frames`: framed charts.
-/

universe u

noncomputable section

open CategoryTheory ClassicalLanglands ClassicalLanglands.DeRhamForm DerivedGeometry
open DerivedGeometry.SmoothCrystals SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Point
open SatakeTheory.CoarseFunctor.Spencer SatakeTheory.CoarseFunctor.Fibres
open scoped TensorProduct

attribute [local instance] functionsModule

namespace SatakeTheory.MainEquivalence

variable {k A W C : Type u} [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing W]
  [Algebra k W] [CommRing C] [Algebra k C] [Algebra A C] [IsScalarTower k A C] [Algebra W C]
  [IsScalarTower k W C]

section Assembly

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.Smooth k W] [Algebra.Smooth A C] [Algebra.Smooth W C]

variable (k A C) in
omit [CharZero k] [Algebra.Smooth A C] in
/-- Derived inverse image along the structure map. -/
theorem isDerivedInverseImage_derivedPullback :
    IsDerivedInverseImage k A C (derivedPullback (IsScalarTower.toAlgHom k A C)) := by
  have key (G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k C))) (a b : Algebra A C)
      (ha : @IsScalarTower k A C _ a.toSMul _) (hb : @IsScalarTower k A C _ b.toSMul _) (h : a = b)
      (h' : letI := a; IsDerivedInverseImage k A C G) :
      letI := b; IsDerivedInverseImage k A C G := by
    subst h
    exact h'
  exact key _ (IsScalarTower.toAlgHom k A C).toRingHom.toAlgebra _ _ _
    (Algebra.algebra_ext _ _ fun _ => rfl)
      (isInverseImageAlong_derivedPullback (IsScalarTower.toAlgHom k A C))

variable {G L : Type u} [LieRing G] [LieAlgebra k G] [Module.Finite k G] [LieRing L]
  [LieAlgebra k L] {d : ℕ} {b : Module.Basis (Fin d) k L}
  (hb : ∀ i j, ⁅b i, b j⁆ ∈ Submodule.span k (b '' {l | l < i ∧ l < j}))
  {κ : G × L →ₗ[k] Derivation W C C} (hκ : IsBaseChange C κ)
  (hlie : ∀ x y, κ ⁅x, y⁆ = ⁅κ x, κ y⁆)
  {δ : L →ₗ[k] Derivation k A A} (hδlie : ∀ x y, δ ⁅x, y⁆ = ⁅δ x, δ y⁆)
  (hδ : ∀ x a, κ (0, x) (algebraMap A C a) = algebraMap A C (δ x a))
  (hC : ∀ c : C, ∃ M : Submodule A C, M.FG ∧ c ∈ M ∧ ∀ x, ∀ y ∈ M, κ (0, x) y ∈ M)
  {F : Fin d → C} (hF : ∀ j, κ (0, b j) (F j) = 1)
  (hF' : ∀ i j, i < j → κ (0, b i) (F j) = 0)
  {m : ℕ} (c : CoordinateSystem k A (Fin m)) (J : ModuleCat.{u} (differentialOperators k A))
  [Injective J] {I : Ideal A} (hI : ∀ x, ∀ a ∈ I, δ x a ∈ I)
  {T : ModuleCat.{u} (differentialOperators k A)} {ι : T ⟶ J} [Mono ι]
  (hT : ∀ x : J, x ∈ Set.range ι.hom ↔
    ∃ n, ∀ a ∈ I ^ n, (mulOperator a : differentialOperators k A) • x = 0)
  {p : ℕ} (hp : Module.finrank k G ≤ p)

include hb hκ hlie hδlie hδ hC hF hF' c J hI hT hp in
/-- **Direct images from a chart with coordinates**: above the dimension of the first factor there
are no extensions of the inverse image of the free module by that of the torsion. -/
theorem subsingleton_hom_of_coordinates :
    Subsingleton ((derivedPullback (IsScalarTower.toAlgHom k W C)).obj
      ((DerivedCategory.singleFunctor _ ((p : ℤ) + 1)).obj
        (ModuleCat.of (differentialOperators k W) (differentialOperators k W))) ⟶
      (derivedPullback (IsScalarTower.toAlgHom k A C)).obj
        ((DerivedCategory.singleFunctor _ 0).obj T)) := by
  let : LieRingModule (G × L) k := trivialLieRingModule _ k
  have : LieRinehartRing k (G × L) := lieRinehartRing_of_trivial fun _ _ => rfl
  let ρ : FieldAction k (G × L) (differentialOperators k C) :=
    { coeff := algebraMap k (differentialOperators k C)
      field := (relativeOperator k W C).comp κ.toAddMonoidHom
      field_smul := fun a x => (congrArg (relativeOperator k W C) (κ.map_smul a x)).trans <|
        Subtype.ext (LinearMap.ext fun _ => rfl)
      field_lie := fun x y => (congrArg (relativeOperator k W C) (hlie x y)).trans
        ((relativeAction k W C).field_lie _ _)
      field_mul_coeff := fun x a => (Algebra.commutes a _).symm.trans <|
        (add_zero _).symm.trans (congrArg _ (map_zero _).symm) }
  have : FiniteDimensional k L := .of_basis b
  have hlie' (x y : L) : κ (0, ⁅x, y⁆) = ⁅κ (0, x), κ (0, y)⁆ := by
    rw [← hlie]
    exact congrArg κ (Prod.ext (lie_self (0 : G)).symm rfl)
  have h := subsingleton_hom_of_forms (ρ := ρ) (fun _ => rfl) hκ (fun _ => rfl)
    ((inverseImage k A C).obj T) (p := p) fun θ hθ =>
      exists_diff_eq_of_finrank_le (fun _ _ => rfl) b hb
        (exists_relativeOperator_smul_eq hb (κ := κ ∘ₗ LinearMap.inr k G L) hlie' hδlie hδ hC hF
          hF' c J hI hT) hp θ hθ
  obtain ⟨e⟩ := nonempty_single_iso (isDerivedInverseImage_derivedPullback k A C) T
  exact ⟨fun f g => (cancel_mono e.hom).1 (h.elim _ _)⟩

end Assembly

section Frames

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k A W C E B : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing W] [Algebra k W] [Algebra.Smooth k W]
  [CommRing C] [Algebra k C] [Algebra A C] [IsScalarTower k A C] [Algebra.Smooth A C] [Algebra W C]
  [IsScalarTower k W C] [Algebra.Smooth W C] [Ring E] [Algebra k E] [Module.Finite k E] [Ring B]
  [Algebra k B] {N : Ideal E} [N.IsTwoSided] (hN : IsNilpotent N) {s : B →ₐ[k] E}
  (hs : Function.Injective s) (hsN : IsCompl (LinearMap.range s.toLinearMap) (N.restrictScalars k))
  {r : ℕ} {κ : E × (Fin r → k) →ₗ[k] Derivation W C C} (hκ : IsBaseChange C κ)
  {g : C ⊗[k] E} (hg : IsUnit g)
  (hκg : ∀ x, (((κ x : C →ₗ[W] C).restrictScalars k).rTensor E) g = g * (1 ⊗ₜ x.1)) {t : Fin r → C}
  (ht : ∀ x i, κ x (t i) = algebraMap k C (x.2 i))
  {δ : E × (Fin r → k) →ₗ[k] Derivation k A A} (hδlie : ∀ x y, δ ⁅x, y⁆ = ⁅δ x, δ y⁆)
  (hδ : ∀ x a, κ x (algebraMap A C a) = algebraMap A C (δ x a))
  (hC : ∀ c : C, ∃ M : Submodule A C, M.FG ∧ c ∈ M ∧ ∀ x, ∀ y ∈ M, κ x y ∈ M)
  {m : ℕ} (c : CoordinateSystem k A (Fin m)) (J : ModuleCat.{u} (differentialOperators k A))
  [Injective J] {I : Ideal A} (hI : ∀ x, ∀ a ∈ I, δ x a ∈ I)
  {T : ModuleCat.{u} (differentialOperators k A)} {ι : T ⟶ J} [Mono ι]
  (hT : ∀ x : J, x ∈ Set.range ι.hom ↔
    ∃ n, ∀ a ∈ I ^ n, (mulOperator a : differentialOperators k A) • x = 0)
  {p : ℕ} (hp : Module.finrank k B ≤ p)

include hN hs hsN hκ hg hκg ht hδlie hδ hC c J hI hT hp in
/-- **Direct images from a framed chart**, the algebra: in degrees greater than the dimension of `B`
there are no extensions of the inverse image of the free module of `W` by the inverse image of the
torsion of an injective module of `A`. -/
theorem subsingleton_hom_of_frames :
    Subsingleton ((derivedPullback (IsScalarTower.toAlgHom k W C)).obj
      ((DerivedCategory.singleFunctor _ ((p : ℤ) + 1)).obj
        (ModuleCat.of (differentialOperators k W) (differentialOperators k W))) ⟶
      (derivedPullback (IsScalarTower.toAlgHom k A C)).obj
        ((DerivedCategory.singleFunctor _ 0).obj T)) := by
  obtain ⟨L, d, b, F, κ', h1, h2, h3, h4, h5, h6⟩ :=
    exists_frameCoordinates hN hs hsN hκ hg hκg ht
  have : Module.Finite k B := .of_injective s.toLinearMap hs
  exact subsingleton_hom_of_coordinates h4 h1 h2 (δ := δ ∘ₗ L.toSubmodule.subtype)
    (fun x y => hδlie x y) (fun x a => (DFunLike.congr_fun (h3 x) _).trans (hδ x a))
    (fun c => (hC c).imp fun M h => ⟨h.1, h.2.1, fun x y hy => h3 x ▸ h.2.2 x y hy⟩)
    (fun j => (h3 (b j)).symm ▸ h5 j) (fun i j hij => (h3 (b i)).symm ▸ h6 i j hij) c J
    (fun x => hI x) hT hp

end Frames

end SatakeTheory.MainEquivalence
