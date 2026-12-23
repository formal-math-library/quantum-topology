import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ComplexClasses
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.CarriedImages
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LineKernels
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairsAsChains
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootLifts
import Canon.Lemmas.MainEquivalence.Punctured.Proofs.LinesFromBase

/-!
# Coefficients of products with a kernel, if a power of the kernel is a line at a pair

A kernel on pairs of bundles over a smooth domain may have, at a pair whose first bundle is an atlas
of the bundles of a type, the same power as an invertible sheaf from the base.  Then the kernel is
itself such a sheaf at this pair, with the same power.  So the coefficients of products with the
kernel there are those for the type, times a line.

## Main results

* `MainEquivalence.exists_line_of_pow_eq`: crystals on affine spaces over a domain.
* `MainEquivalence.complexClass_shift_eq`: products with a line, up to shifts.
* `MainEquivalence.exists_line_iso_coefficient`: the coefficients.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral LanglandsStatement
open DerivedGeometry (ClassicalPrestack Prestack differentialOperators)
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (schemeDeRham SheafClasses pullbackClass)
open LanglandsTheory.BunPicard (inducedFunctor)
open SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor
open SatakeTheory.CoarseFunctor.Joint (moduleCrystal)
open BunUnipotent (IsFreeExtension)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Classes

variable {S B : CommAlgCat.{u} k} [Algebra.Smooth k S]

/-- **A crystal on an affine space with the power of a line from the base** comes from a line. -/
theorem exists_line_of_pow_eq [IsDomain S]
    {b : (affineBase B).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory} {n : ℕ} {x : Fin n → B}
    (hx : IsFreeExtension (affineMap b) x) {K : sheafColours (affineBase B).deRham}
    {l : SheafClasses (affineBase S).deRham} (hl : IsUnit l)
    (h : ∃ m ≠ 0, toSkeleton K ^ m = pullbackClass (deRhamMap b) l ^ m) :
    ∃ (d : SheafClasses ((schemeDeRham k).obj ((algSpec (.of k)).obj (op S))))
      (Λ Λ' : sheafColours (affineBase S).deRham), (∃ m ≠ 0, d ^ m = 1) ∧
        toSkeleton Λ = pullbackClass (deRhamMap (toSpec S)) d * l ∧ Nonempty (Λ ⊗ Λ' ≅ 𝟙_ _) ∧
          Nonempty (K ≅ (colourPullback (deRhamMap b)).obj Λ) := by
  obtain ⟨m, hm, h⟩ := h
  have hb : deRhamMap b = deRhamMap (ofFunctorMap (coyoneda.map (affineMap b).op)) :=
    congrArg deRhamMap (affineMap_injective
      ((Category.comp_id _).trans (Category.comp_id (affineMap b))).symm)
  rw [hb] at h ⊢
  obtain ⟨l', hl', hc⟩ := exists_alongMap_eq_of_pow_eq hx hl hm h
  obtain ⟨l, rfl⟩ := hl
  obtain ⟨d, hd⟩ : ∃ d : SheafClasses ((schemeDeRham k).obj ((algSpec (.of k)).obj (op S))),
      pullbackClass (deRhamMap (toSpec S)) d = l'.val * l⁻¹.val :=
    (bijective_pullbackClass_toSpec S).2 _
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : sheafColours (affineBase S).deRham, toSkeleton Λ = l'.val :=
    Quotient.exists_rep _
  obtain ⟨Λ', i, -⟩ := (isUnit_toSkeleton_iff Λ).1 (hΛ ▸ l'.isUnit)
  refine ⟨d, Λ, Λ', ⟨m, hm, (bijective_pullbackClass_toSpec S).1 ?_⟩, ?_, i,
    toSkeleton_eq_toSkeleton_iff.1 (hc.trans ((congrArg _ hΛ.symm).trans
      (SatakeTheory.Tori.toSkeleton_colourPullback _ _).symm))⟩
  · refine (map_pow _ _ _).trans ((congrArg (· ^ m) hd).trans (Eq.trans ?_ (map_one _).symm))
    rw [mul_pow, hl', ← mul_pow, l.mul_inv, one_pow]
  · rw [hΛ, hd, mul_assoc, l.inv_mul, mul_one]

/-- Complexes with the class of a product with a line. -/
theorem nonempty_iso_of_complexClass
    {D C : DerivedCategory (ModuleCat.{u} (differentialOperators k S))}
    {l : SheafClasses ((schemeDeRham k).obj ((algSpec (.of k)).obj (op S)))}
    (h : complexClass D = complexClass C * l) : Nonempty ((moduleCrystal k S).obj D ≅
      (hoTensor l).obj ((moduleCrystal k S).obj C)) :=
  Prestack.sheafClass_eq_iff.1 (h.trans (sheafClass_hoTensor _ _).symm)

/-- The classes of complexes whose sheaves are products with a line, up to shifts. -/
theorem complexClass_shift_eq {D C : DerivedCategory (ModuleCat.{u} (differentialOperators k S))}
    {Λ : sheafColours (affineBase S).deRham}
    (e : Nonempty ((colourComplex (basePoint S)).inv.obj D ≅
      (colourComplex (basePoint S)).inv.obj C ⊗ Λ))
    {d l : SheafClasses ((schemeDeRham k).obj ((algSpec (.of k)).obj (op S)))} {n : ℤ}
    (hΛ : toSkeleton Λ = pullbackClass (deRhamMap (toSpec S)) d *
      (pullbackClass (deRhamMap (toSpec S)) l *
        pullbackClass (Prestack.toPoint _) (shiftClass k (-n)))) :
    complexClass (D⟦2 * n⟧) = complexClass (C⟦n⟧) * (d * l) := by
  let P (m : ℤ) : SheafClasses ((schemeDeRham k).obj ((algSpec (.of k)).obj (op S))) :=
    pullbackClass (Prestack.toPoint _) (shiftClass k m)
  let A : SheafClasses ((schemeDeRham k).obj ((algSpec (.of k)).obj (op S))) →*
    SheafClasses (affineBase S).deRham := pullbackClass (deRhamMap (toSpec S))
  have hi (K : DerivedCategory (ModuleCat.{u} (differentialOperators k S))) :
      toSkeleton ((colourComplex (basePoint S)).inv.obj K) = A (complexClass K) :=
    (toSkeleton_eq_complexClass _).trans (congrArg A (complexClass_eq_of_iso
      ((colourComplex (basePoint S)).asEquivalence.counitIso.app K)))
  have h : A (complexClass D) = A (complexClass C * (d * (l * P (-n)))) := by
    refine (hi D).symm.trans ((toSkeleton_eq_toSkeleton_iff.2 e).trans
      ((Skeleton.toSkeleton_tensorObj _ _).trans ?_))
    rw [map_mul, map_mul, map_mul]
    exact congrArg₂ (· * ·) (hi C) (hΛ.trans (congrArg (fun x => A d * (A l * x))
      (pullbackClass_toPoint _ _).symm))
  have h₁ : P (-n) * P (2 * n) = P n :=
    (map_mul _ _ _).symm.trans (congrArg _ ((shiftClass_add _ _).symm.trans
      (congrArg (shiftClass k) (by ring))))
  have key {M : Type (u + 1)} [CommMonoid M] {a b e : M} (c x y : M) (h : a * b = e) :
      c * (x * (y * a)) * b = c * e * (x * y) := by
    rw [← h]
    ac_rfl
  exact (complexClass_shift D _).trans ((congrArg (· * P (2 * n))
    ((bijective_pullbackClass_toSpec S).1 h)).trans ((key _ d l h₁).trans
      (congrArg (· * _) (complexClass_shift C n).symm)))

end Classes

variable {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom]
  [Flat M.hom] [LocallyOfFinitePresentation M.hom] {j : P ⟶ hopfGroup k H} [IsMonHom j]
  {V : BunPoint X M}

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {L : StackLine (bunStack X (hopfGroup k H))} {R : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)

section Pairs

variable {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}

omit [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- The functions on the base at a pair of bundles whose first one has a type over the base. -/
theorem affineMap_pairsToBase {f : S ⟶ V.algebra} {E : BundlesOfType X π V}
    {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} {a : (rootedPairsOff L p v).obj}
    (o : rootOfType i f E ≅ a.fst) : affineMap ((pointsTo a).comp (pairsToBase L)) =
      rootMapOfType i f E ≫ (squareRootGerbe (lineOver L S)).p.map o.hom :=
  (affineMap_pointsTo_comp (pairsToBase L)).trans ((fromBase_comp _ (rootBase L S) a).trans
    ((Category.comp_id _).trans ((fromBase_comp_map (rootBase L S) o.hom).symm.trans
      (congrArg (· ≫ _) (fromBase_rootPoint _ _)))))

omit [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- These pairs are an affine space over the base if the first bundle is. -/
theorem exists_isFreeExtension_pairsToBase {E : BundlesOfType X π V} {d : ℕ}
    {x : Fin d → E.right.algebra} (hx : IsFreeExtension E.hom.map x)
    {p : U ⟶ (algSpec (.of k)).obj (op V.algebra)} {v : U ⟶ X} {a : (rootedPairsOff L p v).obj}
    (o : rootOfType i (𝟙 _) E ≅ a.fst) : ∃ y : Fin d → (rootedPairsOff L p v).p.obj a,
      IsFreeExtension (affineMap ((pointsTo a).comp (pairsToBase L))) y := by
  let G := squareRootGerbe (lineOver L V.algebra)
  let e₁ : E.right.algebra ≅ G.p.obj (rootOfType i (𝟙 V.algebra) E) :=
    (bunStack X (hopfGroup k H)).p.mapIso (i.symm.app E.right)
  let e₂ : G.p.obj (rootOfType i (𝟙 V.algebra) E) ≅ (rootedPairsOff L p v).p.obj a := G.p.mapIso o
  have h : rootMapOfType i (𝟙 V.algebra) E ≫ e₂.hom = E.hom.map ≫ (e₁ ≪≫ e₂).hom :=
    (congrArg (· ≫ e₂.hom) (Category.id_comp (E.hom.map ≫ e₁.hom))).trans (Category.assoc _ _ _)
  exact ⟨_, hx.of_iso (.refl _) (e₁ ≪≫ e₂) ((Category.id_comp _).trans
    ((affineMap_pairsToBase i o).trans h))⟩

end Pairs

/-- **The coefficients of products with a kernel**, if a power of the kernel is a line at a pair. -/
theorem exists_line_iso_coefficient [IsDomain V.algebra] [Algebra.Smooth k V.algebra]
    {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
    {b : BundlesOfType X π V} [hs : Algebra.Smooth k ((squareRootGerbe L).p.obj
      ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b)
    -- the pair and the kernel
    {E : BundlesOfType X π V} (hE : IsFreeAtlas (BundlesOfType.toAlgebra X π V) E) {d : ℕ}
    {x : Fin d → E.right.algebra} (hx : IsFreeExtension E.hom.map x)
    {U : Over (Spec (CommRingCat.of k))} {p : U ⟶ (algSpec (.of k)).obj (op V.algebra)}
    {v : U ⟶ X} {a : (rootedPairsOff L p v).obj} [Algebra.Smooth k ((rootedPairsOff L p v).p.obj a)]
    (o : rootOfType i (𝟙 _) E ≅ a.fst) {K : sheafColours (rootedPairsOff L p v).deRham}
    {l₀ : SheafClasses (affineBase V.algebra).deRham} (hl₀ : IsUnit l₀)
    (hK : ∃ m ≠ 0, toSkeleton ((colourPullback (deRhamMap (pointsTo a))).obj K) ^ m =
      pullbackClass (deRhamMap ((pointsTo a).comp (pairsToBase L))) l₀ ^ m)
    {l : (SheafClasses ((schemeDeRham k).obj ((algSpec (.of k)).obj (op V.algebra))))ˣ} {n : ℤ}
    (hl : l₀ = pullbackClass (deRhamMap (toSpec V.algebra)) l.val *
      pullbackClass (Prestack.toPoint _) (shiftClass k (-n)))
    -- the coefficient
    {F : StableHomotopy (isStableCategory_halfTwisted L)}
    {D : DerivedCategory (ModuleCat.{u} (differentialOperators k V.algebra))}
    (e : Nonempty (D ≅ ((colourCoefficient a
      (rootMapOfType i (𝟙 _) E ≫ (squareRootGerbe _).p.map o.hom)
        ((squareRootGerbe (lineOver L V.algebra)).p.map o.hom ((i.inv.app E.right).map (ψ E)))).obj
          ((colourPullback (deRhamMap (fiberProductFst _ _))).obj
            ((colourPullback (deRhamMap (rootOver L))).obj
              ((toSheafColours _).obj ((ofHalfTwisted L).obj F))) ⊗ K))⟦2 * n⟧)) :
    ∃ l' : (SheafClasses ((schemeDeRham k).obj ((algSpec (.of k)).obj (op V.algebra))))ˣ,
      (∃ m ≠ 0, l'.val ^ m = l.val ^ m) ∧ Nonempty ((moduleCrystal k V.algebra).obj D ≅
        (hoTensor l'.val).obj ((moduleCrystal k V.algebra).obj
          ((((CoefficientDatum.ofRoots i V ψ hψ).coefficient b).obj F)⟦n⟧))) := by
  obtain ⟨e⟩ := e
  obtain ⟨y, hy⟩ := exists_isFreeExtension_pairsToBase i hx o
  obtain ⟨d', Λ, Λ', ⟨m, hm, hd⟩, hΛ, ⟨h⟩, ⟨e₀⟩⟩ := exists_line_of_pow_eq hy hl₀ hK
  subst hl
  have hs' : Algebra.Smooth k ((squareRootGerbe L).p.obj (R.obj b.right)) := hs
  have ha : Algebra.Smooth k ((squareRootGerbe (lineOver L V.algebra)).p.obj a.fst) :=
    ‹Algebra.Smooth k ((rootedPairsOff L p v).p.obj a)›
  have hE' : Algebra.Smooth k ((squareRootGerbe L).p.obj (R.obj E.right)) :=
    .of_equiv (CommAlgCat.algEquivOfIso
      ((squareRootGerbe (lineOver L V.algebra)).p.mapIso o)).symm
  obtain ⟨t⟩ := nonempty_kernel_iso_coefficientOver i h e₀ (𝟙 _) ψ o (affineMap_pairsToBase i o) rfl
  obtain ⟨t₁⟩ := nonempty_coefficientOver_iso i (𝟙 _) hψ hE hb
  obtain ⟨t₂⟩ := nonempty_coefficientOver_iso_coefficient i hψ (b := b)
  let I := (colourComplex (basePoint V.algebra)).inv
  have hD := complexClass_shift_eq ⟨t.app ((colourPullback (deRhamMap (rootOver L))).obj
    ((toSheafColours _).obj ((ofHalfTwisted L).obj F))) ≪≫
      whiskerRightIso (I.mapIso (t₁.app _ ≪≫ t₂.app F)) Λ⟩ hΛ
  obtain ⟨q⟩ := nonempty_iso_of_complexClass hD
  exact ⟨(IsUnit.of_pow_eq_one hd hm).unit * l, ⟨m, hm, (mul_pow _ _ m).trans
    ((congrArg (· * _) hd).trans (one_mul _))⟩, ⟨(moduleCrystal k V.algebra).mapIso e ≪≫ q⟩⟩

end MainEquivalence

end
