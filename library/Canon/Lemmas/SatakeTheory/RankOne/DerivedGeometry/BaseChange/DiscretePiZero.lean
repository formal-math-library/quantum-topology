import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.SSet.CompApply
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Stable.CofiberFunctor

/-!
# Edges between discrete animated algebras and their maps on `π₀`

An edge between discrete animated algebras is invertible when its map on `π₀` is.  The maps on
`π₀` of the edges of algebras are the maps of algebras, naturally, and a triangle of edges gives a
composite of maps.

## Main results

* `InfinityCat.homEquiv_map_comp_of_compStruct`: the composite of a triangle.
* `DerivedGeometry.exists_piZero_ofAlgebraFunctor_iso`: `π₀` of an algebra.
* `DerivedGeometry.isInvertibleEdge_of_isIso_piZero`: invertibility.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat SatakeTheory.RankOne.InfinityCat
  MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

variable {W S : SSet.{u + 1}} {C : Type (u + 1)} [Category.{u} C] (F : W ⟶ S) (G : S ⟶ nerve C)

/-- A degenerate edge gives an identity. -/
theorem homEquiv_map_id (A : S _⦋0⦌) :
    nerve.homEquiv ((SSet.Edge.id A).map G) = 𝟙 (nerveEquiv (G.app (op ⦋0⦌) A)) := by
  rw [SSet.Edge.map_id]
  exact nerve.homEquiv_id _

/-- Edges over the sides of a triangle give composable maps. -/
theorem homEquiv_map_comp_of_compStruct {x y z : W _⦋0⦌} {a : SSet.Edge x y} {b : SSet.Edge y z}
    {c : SSet.Edge x z} (t : SSet.Edge.CompStruct a b c) {A B C' : S _⦋0⦌} (εa : SSet.Edge A B)
    (εb : SSet.Edge B C') (εc : SSet.Edge A C') (ha : F.app _ a.edge = εa.edge)
    (hb : F.app _ b.edge = εb.edge) (hc : F.app _ c.edge = εc.edge) :
    nerve.homEquiv (εa.map G) ≫ nerve.homEquiv (εb.map G) = nerve.homEquiv (εc.map G) := by
  obtain rfl : F.app _ x = A := by
    rw [← εa.src_eq, ← ha, ← δ_naturality_apply, a.src_eq]
  obtain rfl : F.app _ y = B := by
    rw [← εa.tgt_eq, ← ha, ← δ_naturality_apply, a.tgt_eq]
  obtain rfl : F.app _ z = C' := by
    rw [← εb.tgt_eq, ← hb, ← δ_naturality_apply, b.tgt_eq]
  obtain rfl : a.map F = εa := SSet.Edge.ext ha
  obtain rfl : b.map F = εb := SSet.Edge.ext hb
  obtain rfl : c.map F = εc := SSet.Edge.ext hc
  exact nerve.homEquiv_comp ((t.map F).map G)

/-- Edges out of a strongly initial vertex give composable maps. -/
theorem homEquiv_map_comp_of_isStronglyInitial {x y z : W _⦋0⦌} (hx : IsStronglyInitial x)
    (a : SSet.Edge x y) (b : SSet.Edge y z) (c : SSet.Edge x z) {A B C' : S _⦋0⦌}
    (εa : SSet.Edge A B) (εb : SSet.Edge B C') (εc : SSet.Edge A C')
    (ha : F.app _ a.edge = εa.edge) (hb : F.app _ b.edge = εb.edge)
    (hc : F.app _ c.edge = εc.edge) :
    nerve.homEquiv (εa.map G) ≫ nerve.homEquiv (εb.map G) = nerve.homEquiv (εc.map G) := by
  obtain ⟨t⟩ := hx.nonempty_compStruct a b c
  exact homEquiv_map_comp_of_compStruct F G t εa εb εc ha hb hc

/-- Two edges from a strongly initial vertex have a composite, with the composite map. -/
theorem exists_edge_map_comp {x y z : W _⦋0⦌} (hx : IsStronglyInitial x) (a : SSet.Edge x y)
    (b : SSet.Edge y z) {A B C' : S _⦋0⦌} (εa : SSet.Edge A B) (εb : SSet.Edge B C')
    (ha : F.app _ a.edge = εa.edge) (hb : F.app _ b.edge = εb.edge) :
    ∃ (c : SSet.Edge x z) (εc : SSet.Edge A C'), F.app _ c.edge = εc.edge ∧
      nerve.homEquiv (εc.map G) = nerve.homEquiv (εa.map G) ≫ nerve.homEquiv (εb.map G) := by
  obtain ⟨c⟩ := hx.nonempty_edge z
  have h₀ : F.app _ x = A := by
    rw [← εa.src_eq, ← ha, ← δ_naturality_apply, a.src_eq]
  have h₁ : F.app _ z = C' := by
    rw [← εb.tgt_eq, ← hb, ← δ_naturality_apply, b.tgt_eq]
  exact ⟨c, (c.map F).ofEq h₀ h₁, rfl,
    (homEquiv_map_comp_of_isStronglyInitial F G hx a b c εa εb _ ha hb rfl).symm⟩

end SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

variable (k) in
/-- The edge of a map of algebras between discrete animated algebras. -/
abbrev ofAlgebraEdge {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    SSet.Edge ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A))
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm B)) :=
  (nerve.edgeMk f).map (animatedAlgebras.ofAlgebraFunctor k)

variable (k) in
/-- **`π₀` of the discrete animated algebra of an algebra is the algebra, naturally.** -/
theorem exists_piZero_ofAlgebraFunctor_iso :
    ∃ c : ∀ A : CommAlgCat.{u} k, nerveEquiv ((animatedAlgebras.piZero k).app (op ⦋0⦌)
        ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A))) ≅ A,
      ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B),
        nerve.homEquiv ((ofAlgebraEdge k f).map (animatedAlgebras.piZero k)) ≫ (c B).hom =
          (c A).hom ≫ f := by
  let P := AlgebraPresheaf.IsProductPreserving k
  let L := P.lift (animatedAlgebras.componentsPoints k)
    (animatedAlgebras.isProductPreserving_componentsPoints k)
  let e : L ⋙ AlgebraPresheaf.toAlgebra k ≅ 𝟭 _ :=
    Functor.isoWhiskerRight
      (NatIso.ofComponents (fun A => P.isoMk ((animatedAlgebras.componentsPointsIso k).app A))
        (fun g => ObjectProperty.hom_ext _
          ((animatedAlgebras.componentsPointsIso k).hom.naturality g)) :
        L ≅ AlgebraPresheaf.toPresheaves k) _ ≪≫ AlgebraPresheaf.toAlgebraPointsIso k
  have h : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.piZero k =
      nerveMap (L ⋙ AlgebraPresheaf.toAlgebra k) :=
    (congrArg (animatedAlgebras.ofAlgebraFunctor k ≫ ·) (piZero_eq k)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ nerveMap (AlgebraPresheaf.toAlgebra k))
          (ofAlgebraFunctor_componentsModel k)).trans rfl))
  have key : ∀ Φ : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ nerve (CommAlgCat.{u} k),
      Φ = nerveMap (L ⋙ AlgebraPresheaf.toAlgebra k) →
      ∃ c : ∀ A : CommAlgCat.{u} k, nerveEquiv (Φ.app (op ⦋0⦌) (nerveEquiv.symm A)) ≅ A,
        ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B),
          nerve.homEquiv ((nerve.edgeMk f).map Φ) ≫ (c B).hom = (c A).hom ≫ f := by
    rintro _ rfl
    refine ⟨fun A => e.app A, fun {A B} f => ?_⟩
    rw [nerve.homEquiv_edgeMk_map_nerveMap]
    exact e.hom.naturality f
  obtain ⟨c, hc⟩ := key _ h
  exact ⟨c, fun f => hc f⟩

/-- **An edge between discrete animated algebras that is bijective on `π₀` is invertible.** -/
theorem isInvertibleEdge_of_isIso_piZero {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B)
    (hA : A ∈ discreteAnimatedObjects k) (hB : B ∈ discreteAnimatedObjects k)
    (h : IsIso (nerve.homEquiv (e.map (animatedAlgebras.piZero k)))) :
    InfinityCat.IsInvertibleEdge e := by
  have := animatedAlgebras.quasicategory k
  have hq : Quasicategory (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) := inferInstance
  obtain ⟨J, hJ, hJe⟩ := exists_isEquivalence_toDiscrete k
  let D := InfinityCat.fullSubcomplex (presheafQCat k).obj (discreteVertices k)
  let i : (D : SSet.{u + 1}) ⟶ animatedAlgebras k :=
    Subcomplex.homOfLE fun m x hx v => (hx v).1
  have hi : J ≫ i = animatedAlgebras.ofAlgebraFunctor k :=
    (cancel_mono (InfinityCat.fullSubcomplex (presheafQCat k).obj (animatedVertices k)).ι).1
      ((Category.assoc _ _ _).trans hJ)
  have hΦ : InfinityCat.IsEquivalence (i ≫ animatedAlgebras.piZero k) := by
    refine IsEquivalence.of_comp_left hJe ?_
    rw [← Category.assoc, hi]
    exact (isEquivalence_identity _).of_areNaturallyEquivalent
      (areNaturallyEquivalent_ofAlgebraFunctor_piZero k).symm
  have hA' := (mem_discreteAnimatedObjects_iff k A).1 hA
  have hB' := (mem_discreteAnimatedObjects_iff k B).1 hB
  have hmem : (animatedAlgebras.ι k).app _ e.edge ∈ D.obj (op ⦋1⦌) := by
    intro v
    obtain rfl | rfl : v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
      obtain hv | hv : v.toOrderHom 0 = (0 : Fin 2) ∨ v.toOrderHom 0 = (1 : Fin 2) := by
        generalize v.toOrderHom 0 = t
        fin_cases t <;> simp
      · left; ext a; fin_cases a; exact congrArg Fin.val hv
      · right; ext a; fin_cases a; exact congrArg Fin.val hv
    · exact Set.mem_of_eq_of_mem ((δ_naturality_apply (animatedAlgebras.ι k) 1 e.edge).symm.trans
        (congrArg ((animatedAlgebras.ι k).app _) e.src_eq)) hA'
    · exact Set.mem_of_eq_of_mem ((δ_naturality_apply (animatedAlgebras.ι k) 0 e.edge).symm.trans
        (congrArg ((animatedAlgebras.ι k).app _) e.tgt_eq)) hB'
  let a : (D : SSet.{u + 1}) _⦋0⦌ := ⟨_, (vertex_mem_fullSubcomplex_iff _).2 hA'⟩
  let b : (D : SSet.{u + 1}) _⦋0⦌ := ⟨_, (vertex_mem_fullSubcomplex_iff _).2 hB'⟩
  let e' : SSet.Edge a b := SSet.Edge.mk ⟨_, hmem⟩
    (Subtype.ext ((δ_naturality_apply (animatedAlgebras.ι k) 1 e.edge).symm.trans
      (congrArg ((animatedAlgebras.ι k).app _) e.src_eq)))
    (Subtype.ext ((δ_naturality_apply (animatedAlgebras.ι k) 0 e.edge).symm.trans
      (congrArg ((animatedAlgebras.ι k).app _) e.tgt_eq)))
  have hei : e.edge = i.app _ e'.edge := rfl
  have he : InfinityCat.IsInvertibleEdge (e'.map (i ≫ animatedAlgebras.piZero k)) :=
    isInvertibleEdge_of_edge_eq (f := e.map (animatedAlgebras.piZero k))
      ((congrArg ((animatedAlgebras.piZero k).app _) hei).trans
        (SSet.comp_app_apply _ _ _).symm)
      ((isInvertibleEdge_iff_isIso_homEquiv _).2 h)
  exact isInvertibleEdge_of_edge_eq (f := e'.map i) rfl
    ((hΦ.isInvertibleEdge_of_map e' he).map i)

end SatakeTheory.RankOne.DerivedGeometry
