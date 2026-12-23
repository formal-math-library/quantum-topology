import Canon.Lemmas.InfinityCat.RelativeAdjoint.LinearOfMates
import Canon.Lemmas.SatakeTheory.Existence.ConservativeTransports
import Canon.Lemmas.SatakeTheory.Existence.KeepsAt

/-!
# Kept coCartesian edges, in homotopy categories

A map from one coCartesian fibration over the nerve of a category to another keeps the coCartesian
edges over an arrow just when the functor of homotopy categories keeps the strongly cocartesian
arrows over it, and jointly conservative transports detect isomorphisms of homotopy categories.

## Main results

* `SatakeTheory.KeepsTransports.keepsAt`, `SatakeTheory.KeepsTransports.of_keepsAt`
* `SatakeTheory.AreConservative.detects`
-/

universe w

open CategoryTheory Functor InfinityCat SSet Simplicial
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {D : Type w} [Category.{0} D] {A B : SSet.{w}} {p : A ⟶ nerve D} {q : B ⟶ nerve D}

/-- An edge whose class lifts an arrow lies over it. -/
private theorem edge_over_arrow {a b : A _⦋0⦌} (e : Edge a b) {R S : D} (f : R ⟶ S)
    [h : (indexFunctor p).IsHomLift f (HomotopyCategory.homMk e.toTruncated)] :
    p.app _ e.edge = ComposableArrows.mk₁ f := by
  subst_hom_lift (indexFunctor p) f (HomotopyCategory.homMk e.toTruncated)
  exact ((congrArg ComposableArrows.mk₁ (indexFunctor_map p e)).trans (mk₁_arrowBelow p e)).symm

/-- A coCartesian fibration has strongly cocartesian lifts in homotopy categories. -/
theorem hasLifts_indexFunctor [Quasicategory A] (hp : IsCoCartesianFibration p) :
    HasLifts (indexFunctor p) := by
  rintro R S f x rfl
  exact hp.exists_isStronglyCocartesian x f

/-- Kept coCartesian edges are kept in homotopy categories. -/
theorem KeepsTransports.keepsAt [Quasicategory A] [Quasicategory B] (hp : IsCoCartesianFibration p)
    {Φ : A ⟶ B} (hΦ : Φ ≫ q = p) {R S : D} {f : R ⟶ S} (hf : KeepsTransports p q Φ f)
    (x : ((truncation 2).obj A).HomotopyCategory) :
    KeepsAt (indexFunctor p) (indexFunctor q) (mapHomotopyCategory ((truncation 2).map Φ)) f x := by
  intro y φ hφ
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
  have he := edge_over_arrow (p := p) e f
  have h := hf e.edge he (SegalFibration.isCoCartesianEdge_of_isStronglyCocartesian hp e f)
  exact IsCoCartesianEdge.isStronglyCocartesian_homMk (e := e.map Φ) h f
    ((congrArg (fun g : A ⟶ nerve D => g.app _ e.edge) hΦ).trans he)

/-- CoCartesian edges are kept if they are in homotopy categories. -/
theorem KeepsTransports.of_keepsAt [Quasicategory A] [Quasicategory B]
    (hq : IsCoCartesianFibration q) {Φ : A ⟶ B} {R S : D} {f : R ⟶ S}
    (hf : ∀ x, KeepsAt (indexFunctor p) (indexFunctor q)
      (mapHomotopyCategory ((truncation 2).map Φ)) f x) : KeepsTransports p q Φ f := by
  intro e he hec
  let e' : Edge (A.δ 1 e) (A.δ 0 e) := Edge.mk e rfl rfl
  have := hf _ _ (IsCoCartesianEdge.isStronglyCocartesian_homMk (e := e') hec f he)
  exact SegalFibration.isCoCartesianEdge_of_isStronglyCocartesian hq (e'.map Φ) f (he := this)

/-- Jointly conservative transports detect isomorphisms in homotopy categories. -/
theorem AreConservative.detects [Quasicategory B] (hq : IsCoCartesianFibration q) {z : D}
    {ι : Type*} {w : ι → D} {g : ∀ i, z ⟶ w i} (hg : AreConservative q g) :
    Detects (indexFunctor q) g := by
  intro a b d hd h
  obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
  obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq d
  have hec := hg e (edge_over_arrow e (𝟙 z)) fun i => by
    obtain ⟨c, β, hβ, hdβ⟩ := h i
    obtain ⟨c, rfl⟩ := HomotopyCategory.mk_surjective c
    obtain ⟨r, rfl⟩ := TwoCells.exists_homMk_eq β
    obtain ⟨l, hl⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk e.toTruncated ≫
      HomotopyCategory.homMk r.toTruncated)
    rw [← hl] at hdβ
    exact ⟨c, l, r, edge_over_arrow r (g i),
      SegalFibration.isCoCartesianEdge_of_isStronglyCocartesian hq l (g i),
      SegalFibration.isCoCartesianEdge_of_isStronglyCocartesian hq r (g i),
      (TwoCells.nonempty_compStruct_iff e r l).2 hl.symm⟩
  have := IsCoCartesianEdge.isStronglyCocartesian_homMk hec (𝟙 z) (edge_over_arrow e (𝟙 z))
  exact IsStronglyCocartesian.isIso_of_base_isIso (indexFunctor q) (𝟙 z) _

end SatakeTheory
