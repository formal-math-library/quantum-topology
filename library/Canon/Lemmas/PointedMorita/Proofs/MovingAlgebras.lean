import Canon.Bridge.Proofs.InfinityCat.PathObjectLocalization.CoreEquivalence
import Canon.Lemmas.InfinityCat.RelativeNerveContractible
import Canon.Lemmas.PointedMorita.Proofs.CompleteChains
import Canon.Lemmas.PointedMorita.Proofs.MovingComparison
import Canon.Lemmas.PointedMorita.Rescalings

/-!
# Factorization algebras with moving hyperplanes

Factorization algebras on `ℝⁿ` that are constructible for hyperplanes at different positions form
an infinity-category.  Its objects are pairs of a position `s` and an algebra `A` that is
constructible for it.  A map from `(s, A)` to `(t, B)` is a map from the push-forward of `A` along
the rescaling from `s` to `t` to `B`.  The algebras with one fixed position are equivalent to it.
The chains of maps of these pairs are the cells of the Morita category in the direction of the maps.

See more: Gwilliam and Scheimbauer, *Duals and adjoints in higher Morita categories*, Section 3.

## Main definitions

* `FactorizationHomology.movingAlgebras`: the infinity-category of the pairs.

## Main results

* `FactorizationHomology.isEquivalence_fixedPosition`: one position is enough.
* `FactorizationHomology.nonempty_edge_equiv`: the maps between two pairs.
* `FactorizationHomology.areWeaklyEquivalent_slice_movingSpaces`: cells are chains of these maps.
-/

universe u

open CategoryTheory HigherCat SSet Simplicial Opposite InfinityCat CobordismProgram

noncomputable section

namespace FactorizationHomology

open Stratification

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (𝒯 : Set (Set (Fin n)))
  (h : IsSymmetricMonoidal (π.app (op (zeroIndex m)))) (r : SegalGamma)
  (K : Fin (n + 1 + m) → SimplexCategory)

/-- The infinity-categories of factorization algebras on `r` copies of `ℝⁿ` that are constructible
for hyperplanes at given positions.  Rescalings act by push-forward. -/
def algebrasAt : AsSmall.{u} (Codiscrete (Positions K)) ⥤ SSet.{u} :=
  AsSmall.down ⋙ Functor.prod' ((Functor.const _).obj r) (Positions.rescalings K) ⋙
    factorizationCategories π 𝒯 h

/-- The infinity-category of pairs of a position of the hyperplanes and a factorization algebra on
`r` copies of `ℝⁿ` that is constructible for it. -/
def movingAlgebras : SSet.{u} :=
  Export.relativeNerve (algebrasAt π 𝒯 h r K)

variable {K}

/-- The factorization algebras with fixed positions of the hyperplanes, as pairs. -/
def fixedPosition (s : Positions K) :
    (factorizationCategories π 𝒯 h).obj (r, s.toStratification) ⟶ movingAlgebras π 𝒯 h r K :=
  Published2.relativeNerveOfValue (algebrasAt π 𝒯 h r K) (AsSmall.up.obj ⟨s⟩)

/-- **One position of the hyperplanes is enough**: every factorization algebra with moving
hyperplanes can be moved there, in an essentially unique way. -/
theorem isEquivalence_fixedPosition (hπ : ∀ l, IsSymmetricMonoidal (π.app l)) (s : Positions K) :
    InfinityCat.IsEquivalence (fixedPosition π 𝒯 h r s) :=
  Export.relativeNerve.isEquivalence_value
    (fun _ => @quasicategory_mapsOver _ _ _ _ _ (hπ _).isCoCartesianFibration.1 _)
    (NatIso.ofComponents (fun _ => AsSmall.up.mapIso (Codiscrete.iso _ _)) fun _ => rfl)

/-- The maps from `(s, A)` to `(t, B)` are the maps to `B` from the push-forward of `A` along the
rescaling from `s` to `t`. -/
theorem nonempty_edge_equiv (s t : Positions K)
    (A : ((factorizationCategories π 𝒯 h).obj (r, s.toStratification)) _⦋0⦌)
    (B : ((factorizationCategories π 𝒯 h).obj (r, t.toStratification)) _⦋0⦌) :
    Nonempty (Edge ((fixedPosition π 𝒯 h r s).app _ A) ((fixedPosition π 𝒯 h r t).app _ B) ≃
      Edge (((factorizationCategories π 𝒯 h).map (X := (r, s.toStratification))
        (Y := (r, t.toStratification)) (𝟙 r, s.rescaling t)).app _ A) B) :=
  ⟨(Equiv.ofBijective _ (Export.relativeNerve.bijective_edgeOfMap (F := algebrasAt π 𝒯 h r K)
    (i := AsSmall.up.obj ⟨s⟩) (j := AsSmall.up.obj ⟨t⟩)
    (AsSmall.up.map (Codiscrete.iso _ _).hom) fun _ => rfl)).symm⟩

variable {π 𝒯 h}

/-- **The cells in the direction of the maps are chains of maps of pairs.** Let the spaces of chains
of maps between factorization algebras for fixed hyperplanes come from a diagram `Z` of
multi-indices, up to natural weak equivalence.  Then the spaces of cells with moving hyperplanes
are, in the direction of the maps, the spaces of chains of maps between pairs of a position of the
hyperplanes and a factorization algebra that is constructible for it. -/
theorem areWeaklyEquivalent_slice_movingSpaces (hπ : ∀ l, IsSymmetricMonoidal (π.app l))
    {Z : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (hZ : AreWeaklyEquivalent
      ((𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj Z) (factorizationSpaces π 𝒯 h))
    (K : Fin (n + 1 + m) → SimplexCategory) :
    AreWeaklyEquivalent (((movingSpaces π 𝒯 h).obj r).slice (Fin.castAdd m (Fin.last n)) K)
      (classifyingDiagram (movingAlgebras π 𝒯 h r
        ((HigherCat.sliceFunctor (Fin.castAdd m (Fin.last n)) K).obj ⦋0⦌))) := by
  let s : Positions ((HigherCat.sliceFunctor (Fin.castAdd m (Fin.last n)) K).obj ⦋0⦌) :=
    ⟨((line K).obj (op ⦋0⦌)).cut, ((line K).obj (op ⦋0⦌)).strictMono_cut⟩
  let D : SimplexCategoryᵒᵖ ⥤ SegalGamma × (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ :=
    Functor.prod' ((Functor.const _).obj r)
      (HigherCat.sliceFunctor (Fin.castAdd m (Fin.last n)) K).op
  have hiso {F G : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (e : F ≅ G) : AreWeaklyEquivalent F G :=
    .rel _ _ ⟨e.hom, fun _ => HigherCat.isWeakEquivalence_of_isIso _⟩
  have e (X : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)) :
      AreWeaklyEquivalent ((X.obj r).slice (Fin.castAdd m (Fin.last n)) K)
        (D ⋙ Functor.uncurry.obj X) :=
    hiso (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change _ = (X.map (𝟙 _)).app _ ≫ _
      rw [CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).symm)
  have h₁ : AreWeaklyEquivalent
      (classifyingDiagram ((factorizationCategories π 𝒯 h).obj (r, (line K).obj (op ⦋0⦌))))
      (classifyingDiagram (movingAlgebras π 𝒯 h r _)) :=
    .rel _ _ ⟨classifyingDiagramMap (fixedPosition π 𝒯 h r s), fun a =>
      (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_coreMap_of_isEquivalence
        ((isEquivalence_fixedPosition π 𝒯 h r hπ s).ihom_map _))⟩
  have h₂ : AreWeaklyEquivalent (D ⋙ Functor.uncurry.obj Z)
      (Functor.prod' ((Functor.const _).obj r) (line K) ⋙ factorizationSpaces π 𝒯 h) :=
    hZ.whiskerLeft (Functor.prod' ((Functor.const _).obj r) (line K))
  exact .trans _ _ _ (e _) (.trans _ _ _ ((areWeaklyEquivalent_movingSpaces hZ).whiskerLeft D)
    (.trans _ _ _ h₂ (.trans _ _ _ (hiso (chainsIso r K)) h₁)))

end FactorizationHomology
