import Canon.Lemmas.ComplementaryLemmas.CartesianStructure.Products
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.MonoidDiagram
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.AssociatedValue
import Canon.Lemmas.InfinityCat.CatElements.JointEquivalence
import Canon.Lemmas.InfinityCat.CatElements.JointEquivalenceMap
import Canon.Lemmas.InfinityCat.NDeltaUlift
import Canon.Lemmas.InfinityCat.Proofs.PowerComponents
import Canon.Lemmas.InfinityCat.TransportNaturality

/-!
# Values of transformations of monoid diagrams

A map of coCartesian fibrations over one base, the fibres over a vertex being products of other
fibres on both sides: an object is a value of the map, up to equivalence, when its components are.

## Main results

* `InfinityCat.exists_value_of_components`
* `InfinityCat.IsMonoidDiagram.isDeltaMonoidal`: the elements of monoid diagrams.
* `Supplements.exists_value_of_cells`: transformations of monoid diagrams.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

/-- **An object is a value of a map of coCartesian fibrations when its components are**, if the
fibres over its base point are products on both sides. -/
theorem exists_value_of_components {X Y S : SSet.{u}} [Quasicategory S] {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) {θ : X ⟶ Y} (hθ : θ ≫ q = p)
    (hc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (θ.app _ e)) {ι : Type} {s : S _⦋0⦌}
    {t : ι → S _⦋0⦌} {a : ∀ i, Edge s (t i)} {F : ∀ i, (fibre p s : SSet.{u}) ⟶ fibre p (t i)}
    (hF : ∀ i, IsAssociatedFunctor p (a i) (F i)) (hF' : IsEquivalence (Pi.lift F))
    {G : ∀ i, (fibre q s : SSet.{u}) ⟶ fibre q (t i)} (hG : ∀ i, IsAssociatedFunctor q (a i) (G i))
    (hG' : IsEquivalence (Pi.lift G)) {y : Y _⦋0⦌} (hy : q.app _ y = s)
    (h : ∀ i, ∃ (x : X _⦋0⦌) (e : Edge y (θ.app _ x)),
      q.app _ e.edge = (a i).edge ∧ IsCoCartesianEdge q e.edge) :
    ∃ (x : X _⦋0⦌) (e : Edge y (θ.app _ x)),
      q.app _ e.edge = S.σ 0 s ∧ IsCoCartesianEdge q e.edge := by
  have := hp.1
  have := hq.1
  have : Quasicategory Y := quasicategory_of_innerFibration q
  have hpf (v) : Quasicategory (fibre p v : SSet.{u}) := quasicategory_fibre p v
  have hqf (v) : Quasicategory (fibre q v : SSet.{u}) := quasicategory_fibre q v
  choose x e he hec using h
  have hθx (x) : q.app _ (θ.app (op ⦋0⦌) x) = p.app _ x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hθ _) x
  have hx i : p.app _ (x i) = t i := by
    rw [← hθx, ← (e i).tgt_eq, ← (a i).tgt_eq, ← he i]
    exact δ_naturality_apply q 0 _
  let y' : (fibre q s : SSet.{u}) _⦋0⦌ := ⟨y, (vertex_mem_fibre_iff _ _ _).2 hy⟩
  let x' i : (fibre p (t i) : SSet.{u}) _⦋0⦌ := ⟨x i, (vertex_mem_fibre_iff _ _ _).2 (hx i)⟩
  obtain ⟨z, hz⟩ := exists_of_isEquivalence_piLift hF' x'
  obtain ⟨b, hb⟩ := exists_edge_of_isEquivalence_piLift hG' (x := y')
    (y := (fibreMap θ hθ s).app _ z) fun i => by
      obtain ⟨m⟩ := (hG i).nonempty_hoObj_iso hq y' (hec i) (he i) (e i).src_eq
        (y := (fibreMap θ hθ (t i)).app _ (x' i)) (e i).tgt_eq
      obtain ⟨m'⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent
        ((hF i).areNaturallyEquivalent_comp_fibreMap hq θ hθ hc (hG i)) z
      obtain ⟨c, hc⟩ := hz i
      have := (isInvertibleEdge_iff_isIso_homMk c).1 ((isInvertibleEdge_iff_edge _).1 hc)
      exact exists_isInvertibleEdge_of_iso (m ≪≫ ((hoFunctor.map
        (fibreMap θ hθ (t i))).toFunctor.mapIso (@asIso _ _ _ _ _ this)).symm ≪≫ m')
  refine ⟨z.1, b.map (fibre q s).ι, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp q s) _) b.edge).trans
      (CatTransfer.const_app_one _ _)
  · exact isCoCartesianEdge_of_isInvertibleEdge hq.1 _ ((isInvertibleEdge_iff_edge _).1 (hb.map _))

/-- **The elements of a monoid diagram of infinity-categories** form an infinity-category with
compatible tensor products. -/
theorem IsMonoidDiagram.isDeltaMonoidal {n : ℕ}
    {φ : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} n) ⟶ CatInfty.{u}}
    (hφ : IsMonoidDiagram ((NDelta.uliftIso n).inv ≫ φ)) :
    IsDeltaMonoidal n (catElements.proj φ) := by
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have hp : IsCoCartesianFibration (catElements.proj φ) := isCoCartesianFibration_catElementsProj φ
  refine ⟨hp, fun I => ?_⟩
  choose F hF using fun c => IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
    (NDelta.cellEdge I c)
  have := Straightening.quasicategory_catInfty.{u}
  refine ⟨F, hF, isEquivalence_pi_lift_of_functor φ _ ?_ hF⟩
  have he (c : DeltaN.Cell I) : ((NDelta.cellEdge.{u + 1} I c).map
      ((NDelta.uliftIso n).inv ≫ φ)).edge = ((Ulift.edgeUp (NDelta.cellEdge I c)).map φ).edge := by
    refine congrArg (fun x => φ.app (op ⦋1⦌) ⟨x⟩) (ComposableArrows.ext₁ rfl rfl ?_)
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact isEquivalence_pi_functor_congr rfl he ((CatInfty.isEquivalence_pi_lift_iff _).2
    (ComplementaryLemmas.CartesianStructure.bijective_of_isProductCone (hφ I)))

end InfinityCat

namespace Supplements

open InfinityCat

/-- Let `θ` be the map of elements of a transformation of monoid diagrams of infinity-categories. An
object over `I` is a value of `θ`, up to equivalence, when its members over the cells of `I` are. -/
theorem exists_value_of_cells {n : ℕ}
    {φ ψ : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} n) ⟶ CatInfty.{u}}
    (hφ : IsMonoidDiagram ((NDelta.uliftIso n).inv ≫ φ))
    (hψ : IsMonoidDiagram ((NDelta.uliftIso n).inv ≫ ψ)) {θ : catElements φ ⟶ catElements ψ}
    (hθ : θ ≫ catElements.proj ψ = catElements.proj φ)
    (hc : ∀ e, IsCoCartesianEdge (catElements.proj φ) e →
      IsCoCartesianEdge (catElements.proj ψ) (θ.app _ e))
    (I : Fin n → SimplexCategory) (y : (catElements ψ) _⦋0⦌)
    (hy : (catElements.proj ψ).app _ y = NDelta.pt I)
    (h : ∀ c : DeltaN.Cell I, ∃ (x : (catElements φ) _⦋0⦌) (e : SSet.Edge y (θ.app _ x)),
      (catElements.proj ψ).app _ e.edge = (NDelta.cellEdge I c).edge ∧
        IsCoCartesianEdge (catElements.proj ψ) e.edge) :
    ∃ (x : (catElements φ) _⦋0⦌) (e : SSet.Edge y (θ.app _ x)),
      (catElements.proj ψ).app _ e.edge = (NDelta.{u} n).σ 0 (NDelta.pt I) ∧
        IsCoCartesianEdge (catElements.proj ψ) e.edge := by
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨F, hF, hF'⟩ := hφ.isDeltaMonoidal.segal I
  obtain ⟨G, hG, hG'⟩ := hψ.isDeltaMonoidal.segal I
  exact exists_value_of_components hφ.isDeltaMonoidal.isCoCartesianFibration
    hψ.isDeltaMonoidal.isCoCartesianFibration hθ hc hF hF' hG hG' hy h

end Supplements
