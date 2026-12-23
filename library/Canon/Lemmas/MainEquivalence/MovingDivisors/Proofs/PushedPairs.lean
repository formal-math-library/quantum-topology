import Canon.Lemmas.MainEquivalence.MovingDivisors.PairsOver
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ArrowPairs
import Canon.Lemmas.MainEquivalence.Push.PartArrows
import Canon.Lemmas.MainEquivalence.Push.PushPrestack

/-!
# The pairs of bundles with a push

Let `s` be a section of a line over a family `S`, and let the type of bundles for `P` be pushed
along a base change of `s`. A bundle of this type with a push to a fixed bundle is a pair: the
bundle for `G` that it induces, and the isomorphism of this bundle with the one induced from the
push, on the part where `s` has no zeros.

## Main definition

* `MainEquivalence.TypePush.SectionMap.pushedPairs`: the functor to the pairs.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral DerivedGeometry
open LanglandsTheory.BunPicard (inducedFunctor)
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k : Type u} [Field k] {X P M G : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  [GrpObj G] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M}
  {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (r : t.SectionMap s) {E₀ : BundlesOfType X π V₀} (j : P ⟶ G) [IsMonHom j] [IsAffineHom G.hom]
  [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- Maps of bundles of a type lie over `S`. -/
theorem TypePush.SectionMap.base_comp {E E' : BundlesOfType X π V} (m : E ⟶ E') :
    (r.base ≫ E.hom.map) ≫ m.right.map = r.base ≫ E'.hom.map :=
  (Category.assoc _ _ _).trans (congrArg (r.base ≫ ·)
    (congrArg (fun n ↦ n.map) (StructuredArrow.w m)))

/-- The induced bundles over `S` of the bundles with a push. -/
def TypePush.SectionMap.toBundlesOver : (t.pushPrestack c E₀).toBasedCategory ⥤ᵇ
    ((bunStack X G).prod (affineBase S)).toBasedCategory :=
  prodLift { toFunctor := CategoryOfElements.π _ ⋙ StructuredArrow.proj _ _ ⋙ inducedFunctor X j
             w := rfl }
    (ClassicalPrestack.toFunctor (W := t.pushPrestack c E₀) (F := coyoneda.obj (op S))
      (fun z => r.base ≫ z.1.hom.map) fun m => r.base_comp m.1)

variable {g : E₀.right.algebra ⟶ S}
  (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c E E₀), g ≫ r.base ≫ E.hom.map = p.base)

/-- **The pairs of the bundles with a push**: the induced bundle, and its isomorphism with the
bundle that is induced from the push, where the section has no zeros. -/
def TypePush.SectionMap.pushedPairs : (t.pushPrestack c E₀).toBasedCategory ⥤ᵇ
    (fiberProduct (restrictBundles s.partToBase G s.partToCurve)
      (pointsTo (Z := partialBundles s.partToBase G)
        (s.partBundle ((inducedFunctor X j).obj E₀.right) g))).toBasedCategory :=
  pairsOfArrows (r.toBundlesOver j)
    (β := fun z => z.2.inducedArrow r j (hg z.2) ≫
      PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve (𝟙 _) rfl)
    fun {z z'} m => by
      have h₁ := z.2.inducedArrow_comp r j m.1 (hg z.2) (hg _) (r.base_comp m.1)
      have e : z.2.baseChange m.1 = z'.2 := m.2
      rw [e] at h₁
      let n := (inducedFunctor X j).map m.1.right
      have h₂ := PartialBundle.restrictionMap_comm (p := s.partToBase) (v := s.partToCurve) n
        (r.base_comp m.1)
      refine (Category.assoc _ _ _).trans
        ((congrArg (z.2.inducedArrow r j (hg z.2) ≫ ·) h₂).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)

end MainEquivalence

end
