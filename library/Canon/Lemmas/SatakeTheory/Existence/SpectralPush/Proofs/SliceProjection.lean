import Canon.Bridge.Proofs.InfinityCat.FamilySheaves.FibreProductPushforward
import Canon.Bridge.Proofs.InfinityCat.FamilySheaves.LocalPushforward
import Canon.Lemmas.InfinityCat.Operators.ProjectionFormulaConverse
import Canon.Lemmas.InfinityCat.Operators.ProjectionPointwise

/-!
# The projection formula over slices

Let `v : K ⟶ S` be parameters for a family of modules and let pushforward of sheaves along
`z : L ⟶ K` be pointwise.  If the base changes of `z` to left fibrations over `K` that cover its
vertices satisfy the projection formula, then so does `z`, as pullbacks to them detect
isomorphisms of sheaves.  In particular affine left fibrations satisfy the projection formula,
whatever the sheaves on `K` (Ben-Zvi, Francis and Nadler, proof of Proposition 3.10).

## Main results

* `SatakeTheory.isIso_of_forall_pullbackFunctor`: detection of isomorphisms.
* `SatakeTheory.satisfiesProjectionFormula_of_slices`: the projection formula from slices.
* `SatakeTheory.satisfiesProjectionFormula_of_affine`: affine left fibrations.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MarkedPair InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.FamilySheaves
open DerivedGeometry
open scoped Cardinal

noncomputable section

namespace SatakeTheory

variable {M S K L : SSet.{u + 1}} {p : M ⟶ S ⊗ NFin.{u + 1}} [Quasicategory S]
  (hp : IsModuleFamily p)

omit [Quasicategory S] in
/-- Invertibility of the image of an edge depends on the composite map only. -/
theorem isInvertibleEdge_map_of_comp_eq {A B B' C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ B'}
    {g' : B' ⟶ C} (h : f ≫ g = f' ≫ g') {a b : A _⦋0⦌} (e : Edge a b)
    (he : IsInvertibleEdge ((e.map f).map g)) : IsInvertibleEdge ((e.map f').map g') :=
  isInvertibleEdge_of_edge_eq (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) e.edge) he

include hp in
/-- **Pullbacks to maps that cover the vertices detect isomorphisms of sheaves.** -/
theorem isIso_of_forall_pullbackFunctor (v : K ⟶ S) {ι : Type*} {U : ι → SSet.{u + 1}}
    (g : ∀ i, U i ⟶ K) (hg : ∀ c : K _⦋0⦌, ∃ i x, (g i).app _ x = c)
    {A B : ((truncation 2).obj (underlyingQCat (sheaves hp.family v)).obj).HomotopyCategory}
    (d : A ⟶ B)
    (h : ∀ i, IsIso ((HoCat.functor
      (pullbackFunctor hp.family (g i) (rfl : g i ≫ v = g i ≫ v))).map d)) : IsIso d := by
  have hq := hp.isCoCartesianFibration_one
  have : Quasicategory (underlying (sheaves hp.family v).proj : SSet.{u + 1}) :=
    (underlyingQCat (sheaves hp.family v)).property
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective A
  obtain ⟨x', rfl⟩ := Truncated.HomotopyCategory.mk_surjective B
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq
    (E := (underlying (sheaves hp.family v).proj : SSet.{u + 1})) d
  refine (isInvertibleEdge_iff_isIso_class e).1 ?_
  let Ψ := sectionsIso hp.family v
  suffices hE : IsInvertibleEdge (e.map Ψ.inv) from
    isInvertibleEdge_of_edge_eq (f := (e.map Ψ.inv).map Ψ.hom)
      (Ψ.inv_hom_id_app_apply (op ⦋1⦌) e.edge) (hE.map Ψ.hom)
  refine isInvertibleEdge_sectionsOver hq.1 _ fun c => ?_
  obtain ⟨i, y, rfl⟩ := hg c
  have : Quasicategory (underlying (sheaves hp.family (g i ≫ v)).proj : SSet.{u + 1}) :=
    (underlyingQCat (sheaves hp.family (g i ≫ v))).property
  have hi : IsInvertibleEdge (e.map (pullbackFunctor hp.family (g i) (rfl : g i ≫ v = _)).hom) :=
    (isInvertibleEdge_iff_isIso_class _).2 (h i)
  let V : sectionsOver (oneProj p) (g i ≫ v) ⟶
      (InfinityCat.fibre (oneProj p) (v.app _ ((g i).app _ y)) : SSet.{u + 1}) :=
    sectionsOverValue (oneProj p) (g i ≫ v) y
  have he : Ψ.inv ≫ sectionsOverValue (oneProj p) v ((g i).app _ y) =
      (pullbackFunctor hp.family (g i) (rfl : g i ≫ v = _)).hom ≫
        (sectionsIso hp.family (g i ≫ v)).inv ≫ V := by
    have h₂ : restriction (oneProj p) (g i) (rfl : g i ≫ v = _) ≫ V =
        sectionsOverValue (oneProj p) v ((g i).app _ y) :=
      (cancel_mono (InfinityCat.fibre (oneProj p) (v.app _ ((g i).app _ y))).ι).1
        ((Category.assoc _ _ _).trans (restriction_comp_sectionsOverValue_ι (g i) y))
    rw [← h₂, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ V) (sectionsIso_inv_comp_restriction hp.family (g i) rfl)
  exact isInvertibleEdge_map_of_comp_eq he.symm e (hi.map _)

variable [Quasicategory K] {v : K ⟶ S} {z : L ⟶ K}

include hp in
/-- **The projection formula from slices.**  Pointwise pushforward satisfies the projection formula
if its base changes to left fibrations that cover the vertices do. -/
theorem satisfiesProjectionFormula_of_slices (hext : HasPointwisePushforward p v z)
    {G : underlyingQCat (sheaves hp.family (z ≫ v)) ⟶ underlyingQCat (sheaves hp.family v)}
    (adj : InfinityCat.Adjunction (pullbackFunctor hp.family z (rfl : z ≫ v = z ≫ v)) G)
    (h : ∀ c : K _⦋0⦌, ∃ (U L' : SSet.{u + 1}) (g : U ⟶ K) (a : L' ⟶ L) (f : L' ⟶ U)
      (_ : IsPullback a f z g) (x : U _⦋0⦌), leftFibrations g ∧ g.app _ x = c ∧
        ∃ (G' : underlyingQCat (sheaves hp.family (f ≫ g ≫ v)) ⟶
            underlyingQCat (sheaves hp.family (g ≫ v)))
          (adj' : InfinityCat.Adjunction
            (pullbackFunctor hp.family f (rfl : f ≫ g ≫ v = f ≫ g ≫ v)) G'),
          SatisfiesProjectionFormula
            (isSymmetricMonoidalFunctor_pullback hp.family f (rfl : f ≫ g ≫ v = _)) adj') :
    SatisfiesProjectionFormula
      (isSymmetricMonoidalFunctor_pullback hp.family z (rfl : z ≫ v = z ≫ v)) adj := by
  choose U L' g a f hsq x hg hgx G' adj' hpf using h
  have := Operators.isLeftAdjoint_colourFunctor
    (isSymmetricMonoidalFunctor_pullback hp.family z (rfl : z ≫ v = z ≫ v)) adj
  refine Operators.satisfiesProjectionFormula_of_isIso_projectionMap _ adj
    (CategoryTheory.Adjunction.ofIsLeftAdjoint _) fun B A => ?_
  refine Operators.isIso_projectionMap_of_pointwise
    (isSymmetricMonoidalFunctor_pullback hp.family z (rfl : z ≫ v = z ≫ v))
    (fun c => isSymmetricMonoidalFunctor_pullback hp.family (g c) (rfl : g c ≫ v = _))
    (fun c => isSymmetricMonoidalFunctor_pullback hp.family (a c) (square_comp (hsq c).w v))
    (fun c => isSymmetricMonoidalFunctor_pullback hp.family (f c) (rfl : f c ≫ g c ≫ v = _))
    adj (fun c => IsModuleFamily.pullback_square_eq (hsq c).w)
    (fun d hd => isIso_of_forall_pullbackFunctor hp v g (fun c => ⟨c, x c, hgx c⟩) d hd)
    (fun c => ?_) (CategoryTheory.Adjunction.ofIsLeftAdjoint _) B A
  have := (hg c).innerFibration
  have : Quasicategory (U c) := quasicategory_of_innerFibration (g c)
  exact ⟨G' c, adj' c, Adjunction.isExchangeEquivalence_of_isStronglyFinal adj (adj' c)
    (pullbackFunctor hp.family (g c) rfl) (pullbackFunctor hp.family (a c) _)
    (pullbackFunctor_square hp.family (hsq c).w)
    (isStronglyFinal_mapSquare_counitObject hp.family z hext adj (hg c) (hsq c)), hpf c⟩

include hp in
/-- **Affine left fibrations satisfy the projection formula**, whatever the sheaves on the
target. -/
theorem satisfiesProjectionFormula_of_affine (hv : leftFibrations v) (hz : leftFibrations z)
    (haff : IsAffineMorphism z) {w : L ⟶ S} (h : z ≫ v = w)
    {G : underlyingQCat (sheaves hp.family w) ⟶ underlyingQCat (sheaves hp.family v)}
    (adj : InfinityCat.Adjunction (pullbackFunctor hp.family z h) G) :
    SatisfiesProjectionFormula (isSymmetricMonoidalFunctor_pullback hp.family z h) adj := by
  subst h
  refine satisfiesProjectionFormula_of_slices hp
    (hp.hasPointwisePushforward_and_forall_adjoint hv hz haff).1 adj fun c => ?_
  obtain ⟨o, ho, hoc⟩ := exists_isStronglyInitial_slice c
  let g := altSlice.forget (SSet.const c : Δ[0] ⟶ K)
  have hg : leftFibrations g := altSlice.leftFibrations_forget _
  have := hg.innerFibration
  have : Quasicategory (altSlice (SSet.const c : Δ[0] ⟶ K)) := quasicategory_of_innerFibration g
  have hsq : IsPullback (Limits.pullback.fst z g) (Limits.pullback.snd z g) z g :=
    IsPullback.of_hasPullback z g
  obtain ⟨G', adj', hG', -⟩ := hp.exists_adjunction_affine
    (SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hg hv)
    (rfl : Limits.pullback.snd z g ≫ g ≫ v = _)
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hsq hz)
    (haff.of_isPullback hsq hg)
  obtain ⟨hU, hUd⟩ := hp.sheaves_perfect_of_isStronglyInitial (g ≫ v) ho
  exact ⟨_, _, g, _, _, hsq, o, hg, hoc, G', adj',
    hp.satisfiesProjectionFormula_sheaves _ _ hU hUd adj' hG'⟩

end SatakeTheory
