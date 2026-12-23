import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.DatumBaseChange
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FreeAtlas
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ZerosCoefficient
import Canon.Lemmas.MainEquivalence.Punctured.FreePushouts
import Canon.Lemmas.MainEquivalence.Punctured.UnimodularDomain
import Canon.Lemmas.MainEquivalence.Push.FunctionBaseChange
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.UniversalSectionZeros

/-!
# Crystals at a line from coefficients at the zeros of its sections

Let symmetric sheaves on tuples of points have universal invariant arrows to a sheaf on the stack of
lines, and let one of them be the coefficient of a crystal `F` at the zeros of sections. Let a line
have a universal section. Where this section is not zero, the coefficient of `F`, times a line that
is a product over the ordered zeros up to finite order, has a universal arrow to the sheaf at the
line.

## Main results

* `MainEquivalence.IsZerosCoefficient.exists_isUniversalInvariant`: the coefficient where the
  section is not zero.
* `MainEquivalence.exists_isUniversalArrowTo_coefficient`: it has a universal arrow to the sheaf at
  the line.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement
open LanglandsSpectral SatakeTheory SatakeTheory.MainEquivalence DerivedGeometry
open SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (schemeDeRham isStableCategory_qcoh SheafClasses pullbackClass)
open SatakeTheory.CoarseFunctor.Joint (derivedPullback moduleCrystal)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X P M G : Over (Spec (.of k))} [GrpObj P] [GrpObj M] [GrpObj G] {π : P ⟶ M} [IsMonHom π]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {j : P ⟶ G} [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {L : StackLine (bunStack X G)} {r : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : r ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)
  {c : Contraction P} {c' c₁ : Contraction M} {V V₀ : BunPoint X M}
  {ψ₀ : ∀ E : BundlesOfType X π V₀, E.right.algebra}
  {F : StableHomotopy (isStableCategory_halfTwisted L)} {q : ℤ}
  {l₀ : SheafClasses ((schemeDeRham k).obj X)} [IsDomain V.algebra] [Algebra.Smooth k V.algebra]
  {t : TypePush c' V V₀} (ht : t.HasUniversalPush π c₁) {n : ℕ} {x : Fin n → V.algebra}
  {e : Fin n} (he : x e ≠ 0) {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
  (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
  (h : t.IsPullbackFunction c ψ ψ₀) {b : BundlesOfType X π V} [Algebra.Smooth k
    ((squareRootGerbe L).p.obj ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b))]
  (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b) {d : ℕ} {z : Fin d → b.right.algebra}
  (hz : BunUnipotent.IsFreeExtension b.hom.map z)

include ht he h hb hz

/-- **The coefficient where the coordinates have no common zero** is the symmetric sheaf at the
ordered zeros there. -/
theorem IsZerosCoefficient.exists_isUniversalInvariant {ι : Type u} [Fintype ι] {N : TupleSheaf X ι}
    (hN : IsZerosCoefficient i c c' c₁ ψ₀ N F q l₀) {T : Over (Spec (CommRingCat.of k))}
    [Smooth T.hom] {p : T ⟶ (algSpec (.of k)).obj (op (.of k (UnimodularCover x)))}
    {y : ι → (T ⟶ X)} {a : Equiv.Perm ι → (T ⟶ T)}
    (o : (t.sec.pullback (X ◁ unimodularMap x)).IsOrderedZeros p y a) :
    ∃ (l : (SheafClasses ((schemeDeRham k).obj
        ((algSpec (.of k)).obj (op (.of k (UnimodularCover x))))))ˣ)
      (e : (N.restrict o.comp_mul o.comp_zero).obj ⟶
        (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)).obj
          ((hoTensor l.val).obj ((schemeInverse (unimodularMap x)).obj
            ((moduleCrystal k V.algebra).obj
              ((((CoefficientDatum.ofRoots i V ψ hψ).coefficient b).obj F)⟦q⟧))))),
      (∃ m ≠ 0, pullbackClass ((schemeDeRham k).map p) l.val ^ m =
          (∏ i, pullbackClass ((schemeDeRham k).map (y i)) l₀) ^ m) ∧
        IsUniversalInvariant (fun _ : Unit =>
          quotientArrows o.comp_proj (N.restrict o.comp_mul o.comp_zero)) fun _ => e := by
  let V' : BunPoint X M := ⟨.of k (UnimodularCover x), V.torsor.pullback (X ◁ unimodularMap x)⟩
  let v : V ⟶ V' := ⟨CommAlgCat.ofHom (IsScalarTower.toAlgHom k V.algebra _), .ofPullback _ _⟩
  have : IsDomain V'.algebra := UnimodularCover.isDomain he
  have : Algebra.Smooth k V'.algebra := Algebra.Smooth.comp k V.algebra (UnimodularCover x)
  let t' : TypePush c' V' V₀ :=
    t.baseChange v (.ofPullback t.line _) (s := t.sec.pullback (X ◁ unimodularMap x)) rfl
  let ψ' (E : BundlesOfType X π V') : E.right.algebra := ψ ((StructuredArrow.map v).obj E)
  have hψ' {E E' : BundlesOfType X π V'} (m : E ⟶ E') : m.right.map (ψ' E) = ψ' E' :=
    hψ ((StructuredArrow.map v).map m)
  have h' : t'.IsPullbackFunction c ψ' ψ₀ := h.baseChange v _ rfl
  obtain ⟨b', β, hP, hβ⟩ := BundlesOfType.exists_baseChange v b
  let δ := CoefficientDatum.ofRootsHom i hψ hψ' v fun _ => rfl
  obtain ⟨_, ⟨ε⟩⟩ := δ.exists_coefficient_iso_of_isPushout hz.smooth hP
  have h₂ := hN t' (ht.baseChange π v _ rfl) hψ' h' (hb.of_baseChange v hβ)
    (hz.of_isPushout hP.flip) o
  obtain ⟨l, e', hl, he'⟩ := h₂
  let D := CoefficientDatum.ofRoots i V ψ hψ
  exact ⟨l, _, hl, he'.comp_iso ((hoTensor l.val).mapIso ((moduleCrystal k V'.algebra).mapIso
    ((shiftFunctor _ q).mapIso (ε.app F) ≪≫
      (((derivedPullback v.map.hom).commShiftIso q).app _).symm) ≪≫
        (Joint.derivedPullbackCompModuleCrystal v.map.hom).app (((D.coefficient b).obj F)⟦q⟧)))⟩

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {I : Type*} {ι : I → Type u}
  [∀ j, Fintype (ι j)] {N : ∀ j, TupleSheaf X (ι j)}
  {Q : sheafColours (bunStack X (lineUnits k)).deRham}
  {τ : ∀ j, (N j).obj ⟶ (colourPullback (divisorOfTuple X (ι j))).obj Q}
  (hτ : IsUniversalInvariant (fun j => (N j).onArrows fun σ =>
    colourPullback_of_comp (tuplesDiagonal_divisorOfTuple σ)) τ)
  {Q' : StableHomotopy (isStableCategory_qcoh (bunStack X (lineUnits k)).deRham)}
  (β : (toSheafColours _).obj Q' ≅ Q) {ℓ : BunPoint X (lineUnits k)} [Algebra.Smooth k ℓ.algebra]
  (hℓ : (bunStack X (lineUnits k)).HasInfinitesimalLifting ℓ) {l : I}
  (hl : ∀ l', Fintype.card (ι l') = Fintype.card (ι l) → l' = l)
  (hd : HasFibreDegree (S := (algSpec (.of k)).obj (op ℓ.algebra))
    (ℓ.torsor.associatedBundle (FDComod.character k (1 : ℤ))) (Fintype.card (ι l)))
  (hN : IsZerosCoefficient i c c' c₁ ψ₀ (N l) F q l₀) {m : ℓ ⟶ ⟨V.algebra, t.line⟩}
  (hm : IsUniversalSection m t.sec) (hx : IsSectionCoordinates m t.sec x)

include hτ β hℓ hl hd hN hm hx

/-- **The coefficient of the universal section**, where it is not zero, has a universal arrow to the
sheaf at the line, up to a line that is a product over the ordered zeros of the section. There it is
the given arrow on tuples. -/
theorem exists_isUniversalArrowTo_coefficient :
    ∃ (T : Over (Spec (CommRingCat.of k)))
      (p : T ⟶ (algSpec (.of k)).obj (op (.of k (UnimodularCover x)))) (y : ι l → (T ⟶ X))
      (a : Equiv.Perm (ι l) → (T ⟶ T))
      (o : (t.sec.pullback (X ◁ unimodularMap x)).IsOrderedZeros p y a)
      (β' : (colourPullback (tupleMap y)).obj ((colourPullback (divisorOfTuple X (ι l))).obj Q) ≅
        (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)).obj
          ((schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map m.map.op)).obj
            ((restrictToLine ℓ).obj Q')))
      (w : (SheafClasses ((schemeDeRham k).obj
        ((algSpec (.of k)).obj (op (.of k (UnimodularCover x))))))ˣ)
      (e : ((N l).restrict o.comp_mul o.comp_zero).obj ⟶
        (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)).obj
          ((hoTensor w.val).obj ((schemeInverse (unimodularMap x)).obj
            ((moduleCrystal k V.algebra).obj
              ((((CoefficientDatum.ofRoots i V ψ hψ).coefficient b).obj F)⟦q⟧)))))
      (u : (hoTensor w.val).obj ((schemeInverse (unimodularMap x)).obj
          ((moduleCrystal k V.algebra).obj
            ((((CoefficientDatum.ofRoots i V ψ hψ).coefficient b).obj F)⟦q⟧))) ⟶
        (schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map m.map.op)).obj
          ((restrictToLine ℓ).obj Q')),
      Smooth T.hom ∧ (∃ m ≠ 0, pullbackClass ((schemeDeRham k).map p) w.val ^ m =
        (∏ i, pullbackClass ((schemeDeRham k).map (y i)) l₀) ^ m) ∧
      IsUniversalInvariant (fun _ : Unit =>
        quotientArrows o.comp_proj ((N l).restrict o.comp_mul o.comp_zero)) (fun _ => e) ∧
      (schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map m.map.op)).IsUniversalArrowTo u ∧
      e ≫ (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)).map u =
        (colourPullback (tupleMap y)).map (τ l) ≫ β'.hom := by
  have h₀ := exists_isUniversalArrowTo_zeros hτ β hℓ hl hd hm hx
  obtain ⟨T, p, y, a, o, β', hT, hu⟩ := h₀
  have h₁ := hN.exists_isUniversalInvariant i ht he hψ h hb hz o
  obtain ⟨w, e, hw, he⟩ := h₁
  obtain ⟨u, hu⟩ := hu he
  exact ⟨T, p, y, a, o, β', w, e, u, hT, hw, he, hu⟩

end MainEquivalence

end
