import Canon.Lemmas.DerivedGeometry.FibreProduct.VerticalTriangles
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineOpenImmersion
import Canon.Lemmas.InfinityCat.LeftClasses.Reflection

/-!
# Reflections of points to ordinary algebras

In a left fibration over animated algebras every point over `A` has a universal edge to a point
over an ordinary algebra, namely over `π₀ A`: every map from the point to a point over an ordinary
algebra factors through this edge in exactly one way, up to homotopy.

## Main results

* `DerivedGeometry.exists_isUniversalArrow_discreteVertex`: the case of animated algebras.
* `DerivedGeometry.exists_discreteReflection`: left fibrations.
* `SatakeTheory.MainEquivalence.exists_ordinaryReflection`: prestacks.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.ArrowVertex (pullbackSimplex fst_pullbackSimplex)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}

/-- Every animated algebra has a universal arrow to an ordinary algebra, and this arrow is an
isomorphism on `π₀`. -/
theorem exists_isUniversalArrow_discreteVertex (X : (animatedAlgebras k) _⦋0⦌) :
    ∃ (A : CommAlgCat.{u} k) (ε : Edge X (discreteVertex A)),
      IsUniversalArrow (animatedAlgebras.ofAlgebraFunctor k) ε ∧
        IsIso (nerve.homEquiv (ε.map (animatedAlgebras.piZero k))) := by
  obtain ⟨adj⟩ := nonempty_adjunction_piZero k
  have key : ∀ b : (nerve (CommAlgCat.{u} k)) _⦋0⦌, b = (animatedAlgebras.piZero k).app _ X →
      ∃ ε : Edge X ((animatedAlgebras.ofAlgebraFunctor k).app _ b),
        IsUniversalArrow (animatedAlgebras.ofAlgebraFunctor k) ε ∧
          IsIso (nerve.homEquiv (ε.map (animatedAlgebras.piZero k))) := by
    rintro _ rfl
    obtain ⟨e, he, hu⟩ := adj.isUnitTransformation.2.2 X
    obtain rfl : e = MapEdge.component adj.unit adj.ι₀_unit adj.ι₁_unit X := Edge.ext he
    exact ⟨_, hu, animatedAlgebras.isIso_piZero_unit adj X⟩
  exact ⟨_, key _ (nerveEquiv.symm_apply_apply _)⟩

/-- A point over an ordinary algebra that is strongly initial among the points over ordinary
algebras has, up to homotopy, exactly one edge to each of these. -/
theorem nonempty_edge_of_isStronglyInitial (hp : leftFibrations p) {A B : CommAlgCat.{u} k}
    {x y : P _⦋0⦌} (hx : p.app _ x = discreteVertex A) (hy : p.app _ y = discreteVertex B)
    (h : IsStronglyInitial (pullbackSimplex (f := p) (g := animatedAlgebras.ofAlgebraFunctor k) x
      (nerveEquiv.symm A) hx)) :
    Nonempty (Edge x y) ∧ ∀ f f' : Edge x y, edgeClass f = edgeClass f' := by
  let r := Limits.pullback.fst p (animatedAlgebras.ofAlgebraFunctor k)
  obtain ⟨s⟩ := h.nonempty_edge (pullbackSimplex y (nerveEquiv.symm B) hy)
  let s' : Edge x y :=
    (s.map r).ofEq (fst_pullbackSimplex _ _ hx) (fst_pullbackSimplex _ _ hy)
  have main : ∀ f : Edge x y, edgeClass f = edgeClass s' := fun f ↦ by
    obtain ⟨e, he, ⟨τ⟩⟩ :=
      DiscretePoint.exists_edge_over hp (x := ⟨x, A, hx⟩) (y := ⟨y, B, hy⟩) f
    obtain ⟨e', he', -⟩ := exists_edge_pullbackSimplex _ hx hy e he
    obtain ⟨σ⟩ := LeftClass.nonempty_compStruct_id h e' s
    refine Eq.trans ?_ (LeftClass.edgeClass_eq_of_compStruct
      ((σ.map r).ofEq (f₀₁ := e) (f₁₂ := Edge.id y) (f₀₂ := s') he' ?_ rfl))
    · exact (Truncated.HomotopyCategory.homMk_comp_homMk τ.toTruncated).symm.trans
        ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _))
    · rw [Edge.map_id, Edge.id_edge, Edge.id_edge]
      exact congrArg (P.σ 0) (fst_pullbackSimplex _ _ hy)
  exact ⟨⟨s'⟩, fun f f' ↦ (main f).trans (main f').symm⟩

/-- **Reflections.**  Every point of a left fibration over animated algebras has a universal edge
to a point over an ordinary algebra, and this edge is an isomorphism on `π₀`. -/
theorem exists_discreteReflection (hp : leftFibrations p) (y : P _⦋0⦌) :
    ∃ (A : CommAlgCat.{u} k) (y₀ : P _⦋0⦌) (e : Edge y y₀), p.app _ y₀ = discreteVertex A ∧
      IsIso (pointMap (animatedAlgebras.piZero k) p e) ∧
      ∀ (B : CommAlgCat.{u} k) (z : P _⦋0⦌), p.app _ z = discreteVertex B →
        ∀ m : hoObj y ⟶ hoObj z, ∃! t : hoObj y₀ ⟶ hoObj z, edgeClass e ≫ t = m := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  obtain ⟨T, r, hr, c, hc, rfl⟩ : ∃ (T : SSet.{u + 1}) (r : T ⟶ P) (_ : leftFibrations r)
      (c : T _⦋0⦌), IsStronglyInitial c ∧ r.app _ c = y :=
    ⟨_, _, altSlice.leftFibrations_forget _, exists_slice_vertex y⟩
  have hq : leftFibrations (r ≫ p) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp r p hr hp
  obtain ⟨A, ε, hu, hε⟩ := exists_isUniversalArrow_discreteVertex ((r ≫ p).app _ c)
  obtain ⟨d, a, hd, ha⟩ := hq.exists_edge_lift c ε
  refine ⟨A, r.app _ d, a.map r, hd, ?_, fun B z hz ↦
    LeftClass.existsUnique_comp_eq hr hc a fun t ht ↦ nonempty_edge_of_isStronglyInitial hq hd
      (by rw [← hz, ← ht]; rfl) (isStronglyInitial_pullbackSimplex hq hc a hd ε ha hu)⟩
  exact isIso_homEquiv_of_edge_eq (e := ε.map (animatedAlgebras.piZero k))
    (congrArg ((animatedAlgebras.piZero k).app _) ha).symm inferInstance

end DerivedGeometry

namespace SatakeTheory.MainEquivalence

open DerivedGeometry

/-- Every point of a prestack has a universal edge to a point over an ordinary algebra. -/
theorem exists_ordinaryReflection {k : Type u} [CommRing k] {Y : Prestack k} (y : Y.points _⦋0⦌) :
    ∃ (A : CommAlgCat.{u} k) (y₀ : Y.points _⦋0⦌) (e : Edge y y₀), Y.proj.app _ y₀ =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A) ∧
      IsIso (nerve.homEquiv ((e.map Y.proj).map (animatedAlgebras.piZero k))) ∧
      ∀ (B : CommAlgCat.{u} k) (z : Y.points _⦋0⦌), Y.proj.app _ z =
          (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ B) →
        ∀ p : hoObj y ⟶ hoObj z, ∃! t : hoObj y₀ ⟶ hoObj z, edgeClass e ≫ t = p :=
  exists_discreteReflection Y.2 y

end SatakeTheory.MainEquivalence
