import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SpacesInvertible
import Canon.Lemmas.Quasicategory.CurryEvaluation
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Cotangent.StrictDerivation
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.SplitPairPoints

/-!
# Acyclic surjections give invertible maps of points

Over a `ℚ`-algebra a surjective map `S ⟶ T` of dg algebras with acyclic kernel is a trivial
fibration on the cycles of degree zero of `S ⊗ Ω(Δ^•) ⟶ T ⊗ Ω(Δ^•)`, so on the spaces of points
of polynomial algebras, and its map of functors of points is invertible.  Neither algebra has to be
semifree.

## Main results

* `DerivedGeometry.isInvertibleEdge_kanPresheaves`: pointwise homotopy equivalences are invertible.
* `DerivedGeometry.isInvertibleEdge_cyclePointsMap`: the invertibility for an acyclic surjection.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SimplicialCategory Opposite DirectSum InfinityCat.FunctorNerve MvPolynomial

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces in
/-- A map of functors to Kan complexes that is a homotopy equivalence at every object is
invertible. -/
theorem isInvertibleEdge_kanPresheaves {C : Type} [Category.{u} C]
    {F G : Cᵒᵖ ⥤ InfinityCat.Kan.{u}} (η : F ⟶ G)
    (h : ∀ a, InfinityCat.IsHomotopyEquivalence (η.app a).hom) :
    ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}).IsInvertibleEdge
      ((kanPresheaves C).app (op ⦋1⦌) (ComposableArrows.mk₁ η)) := by
  refine InfinityCat.isInvertibleEdge_of_components (SSet.Edge.mk' _) fun v => ?_
  obtain ⟨a, rfl⟩ : ∃ a : AsSmall.{u + 1} Cᵒᵖ, ComposableArrows.mk₀ a = v :=
    ⟨(v : ComposableArrows _ 0).obj 0, ComposableArrows.ext₀ rfl⟩
  refine cast (congrArg SSet.infinityCategoryOfSpaces.IsInvertibleEdge ?_)
    (InfinityCat.isInvertibleEdge_ofNerve _ (h (AsSmall.down.obj a)))
  rw [kanPresheaves, ofFunctorNerve, ← curry_natural_right]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app (SSet.curry_comp_evalAt
    (evalNerve Cᵒᵖ InfinityCat.Kan.{u} ≫ kanToSpaces) _) _) _).symm
  refine congrArg (kanToSpaces.app (op ⦋1⦌)) ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change η.app (AsSmall.down.obj a) = η.app (AsSmall.down.obj a) ≫ G.map (𝟙 (AsSmall.down.obj a))
  rw [CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

variable {k : Type u} [CommRing k] [Algebra ℚ k] {S T : CommDGAlgCat.{u} k} (f : S ⟶ T)
  (hsurj : Function.Surjective f.hom.toAlgHom)
  (hker : ∀ a, f.hom.toAlgHom a = 0 → S.obj.d a = 0 →
    ∃ c, f.hom.toAlgHom c = 0 ∧ S.obj.d c = a)

include hker in
/-- An element of degree zero over a cycle whose restrictions to all faces are cycles differs from
a cycle by an element over zero that vanishes on the faces. -/
theorem exists_cycleAlgebra_correction {n : ℕ} {b : ((tensorForms S).obj (op ⦋n⦌)).obj.carrier}
    (hb : b ∈ ((tensorForms S).obj (op ⦋n⦌)).obj.deg 0)
    (hfb : ((tensorForms T).obj (op ⦋n⦌)).obj.d
      (((tensorFormsHom f).app (op ⦋n⦌)).hom.toAlgHom b) = 0)
    (hvb : HasNoFaces (A := PolynomialForm.formsTensor k S.obj.carrier)
      (formsCoefficients S n (((tensorForms S).obj (op ⦋n⦌)).obj.d b))) :
    ∃ z : (cycleAlgebra S).obj (op ⦋n⦌),
      ((tensorFormsHom f).app (op ⦋n⦌)).hom.toAlgHom z.1 =
          ((tensorFormsHom f).app (op ⦋n⦌)).hom.toAlgHom b ∧
        HasNoFaces (A := PolynomialForm.formsTensor k S.obj.carrier)
          (formsCoefficients S n (b - z.1)) := by
  obtain ⟨c, hc, hfc, hjc, hdc⟩ := exists_boundary_primitive f hker (m := 0)
    (((tensorForms S).obj (op ⦋n⦌)).obj.d_mem hb)
    ((((tensorFormsHom f).app (op ⦋n⦌)).hom.map_d b).trans hfb) hvb
    (((tensorForms S).obj (op ⦋n⦌)).obj.d_d b)
  refine ⟨⟨b - c, sub_mem hb hc, by rw [map_sub, hdc, sub_self]⟩, ?_, ?_⟩
  · show ((tensorFormsHom f).app (op ⦋n⦌)).hom.toAlgHom (b - c) = _
    rw [map_sub, hfc, sub_zero]
  · show HasNoFaces (A := PolynomialForm.formsTensor k S.obj.carrier)
      (formsCoefficients S n (b - (b - c)))
    rwa [sub_sub_cancel]

include hsurj hker in
/-- A cycle over a point lifts. -/
theorem exists_cycleAlgebra_preimage_zero (t : (cycleAlgebra T).obj (op ⦋0⦌)) :
    ∃ z : (cycleAlgebra S).obj (op ⦋0⦌), ((cycleAlgebraMap f).app (op ⦋0⦌)).hom z = t := by
  obtain ⟨s, hs⟩ := LinearMap.rTensor_surjective (PolynomialForm k 0)
    (g := f.hom.toAlgHom.toLinearMap) hsurj (formsCoefficients T 0 t.1)
  obtain ⟨b, rfl⟩ := (formsCoefficients S 0).surjective s
  let b₀ := (decompose ((tensorForms S).obj (op ⦋0⦌)).obj.deg b 0).1
  have hb₀ : ((tensorFormsHom f).app (op ⦋0⦌)).hom.toAlgHom b₀ = t.1 := by
    rw [CommDGAlgCat.map_decompose,
      (formsCoefficients T 0).injective ((formsCoefficients_tensorFormsHom f b).trans hs),
      decompose_of_mem_same _ t.2.1]
  obtain ⟨z, hz, -⟩ := exists_cycleAlgebra_correction f hker (b := b₀)
    (decompose ((tensorForms S).obj (op ⦋0⦌)).obj.deg b 0).2 (by rw [hb₀]; exact t.2.2) trivial
  exact ⟨z, Subtype.ext (hz.trans hb₀)⟩

include hsurj hker in
/-- A sphere of cycles with a filler in the target has a filler over it. -/
theorem exists_cycleAlgebra_preimage {n : ℕ} (t : (cycleAlgebra T).obj (op ⦋n + 1⦌))
    (x : Fin (n + 2) → (cycleAlgebra S).obj (op ⦋n⦌))
    (hx : IsSphere (A := formsPart S 0) fun j => ⟨(x j).1, (x j).2.1⟩)
    (hxt : ∀ j, ((cycleAlgebraMap f).app (op ⦋n⦌)).hom (x j) =
      ((cycleAlgebra T).map (SimplexCategory.δ j).op).hom t) :
    ∃ z : (cycleAlgebra S).obj (op ⦋n + 1⦌),
      ((cycleAlgebraMap f).app (op ⦋n + 1⦌)).hom z = t ∧
        ∀ j, ((cycleAlgebra S).map (SimplexCategory.δ j).op).hom z = x j := by
  obtain ⟨b, hb, hfb, hjb⟩ := exists_boundary_preimage f hsurj (N := 0) t.2.1
    (x := fun j => ⟨(x j).1, (x j).2.1⟩) hx fun j => congrArg Subtype.val (hxt j)
  obtain ⟨z, hz, hzb⟩ := exists_cycleAlgebra_correction f hker hb (by rw [hfb]; exact t.2.2)
    (fun j => (formsCoefficients_δ S j _).symm.trans ((congrArg (formsCoefficients S n)
      ((((tensorForms S).map (SimplexCategory.δ j).op).hom.map_d b).trans
        ((congrArg _ (hjb j)).trans (x j).2.2))).trans (map_zero _)))
  refine ⟨z, Subtype.ext (hz.trans hfb), fun j => Subtype.ext ?_⟩
  have h : ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom (b - z.1) = 0 :=
    (formsCoefficients S n).injective
      ((formsCoefficients_δ S j _).trans ((hzb j).trans (map_zero _).symm))
  rw [map_sub, sub_eq_zero, hjb j] at h
  exact h.symm

include hsurj hker in
/-- An acyclic surjection gives trivial fibrations of spaces of points. -/
theorem hasLiftingProperty_cyclePointsMap (a : (PolynomialAlgebraCat k)ᵒᵖ) (n : ℕ) :
    HasLiftingProperty (SSet.boundary.{u} n).ι ((cyclePointsMap f).app a).hom := by
  constructor
  intro b t sq
  cases n with
  | zero =>
    let t' : a.unop.Ring →ₐ[k] (cycleAlgebra T).obj (op ⦋0⦌) := SSet.yonedaEquiv t
    choose z hz using fun i => exists_cycleAlgebra_preimage_zero f hsurj hker (t' (X i))
    refine CommSq.HasLift.mk'
      { l := SSet.yonedaEquiv.symm
          (MvPolynomial.aeval z : a.unop.Ring →ₐ[k] (cycleAlgebra S).obj (op ⦋0⦌))
        fac_left := SSet.boundary.hom_ext₀
        fac_right := SSet.yonedaEquiv.injective ?_ }
    rw [SSet.yonedaEquiv_comp]
    refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_
    exact MvPolynomial.algHom_ext fun i =>
      (congrArg ((cycleAlgebraMap f).app (op ⦋0⦌)).hom (aeval_X z i)).trans (hz i)
  | succ n =>
    let g (j : Fin (n + 2)) : a.unop.Ring →ₐ[k] (cycleAlgebra S).obj (op ⦋n⦌) :=
      SSet.yonedaEquiv (SSet.boundary.ι j ≫ b)
    let t' : a.unop.Ring →ₐ[k] (cycleAlgebra T).obj (op ⦋n + 1⦌) := SSet.yonedaEquiv t
    have hg : ∀ i, IsSphere (A := formsPart S 0) fun j => ⟨(g j (X i)).1, (g j (X i)).2.1⟩ := by
      intro i
      cases n with
      | zero => trivial
      | succ m =>
        intro p c hpc
        have h : SSet.stdSimplex.δ p ≫ SSet.boundary.ι c.succ ≫ b =
            SSet.stdSimplex.δ c ≫ SSet.boundary.ι p.castSucc ≫ b := by
          rw [← Category.assoc, ← Category.assoc]
          congr 1
          rw [← cancel_mono (SSet.boundary (m + 2)).ι, Category.assoc, Category.assoc,
            SSet.boundary.ι_ι, SSet.boundary.ι_ι]
          exact SSet.stdSimplex.δ_comp_δ hpc
        have h' := congrArg SSet.yonedaEquiv h
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h'
        have e := congrArg Subtype.val (DFunLike.congr_fun (F := a.unop.Ring →ₐ[k]
          (cycleAlgebra S).obj (op ⦋m⦌)) h' (X i))
        exact Subtype.ext e
    have hgt : ∀ i j, ((cycleAlgebraMap f).app (op ⦋n⦌)).hom (g j (X i)) =
        ((cycleAlgebra T).map (SimplexCategory.δ j).op).hom (t' (X i)) := by
      intro i j
      have h := congrArg SSet.yonedaEquiv (congrArg (SSet.boundary.ι j ≫ ·) sq.w)
      rw [← Category.assoc, SSet.yonedaEquiv_comp, ← Category.assoc, SSet.boundary.ι_ι,
        SSet.stdSimplex.yonedaEquiv_δ_comp] at h
      exact DFunLike.congr_fun (F := a.unop.Ring →ₐ[k] (cycleAlgebra T).obj (op ⦋n⦌)) h (X i)
    choose z hz hzj using fun i => exists_cycleAlgebra_preimage f hsurj hker (t' (X i))
      (fun j => g j (X i)) (hg i) (hgt i)
    refine CommSq.HasLift.mk'
      { l := SSet.yonedaEquiv.symm
          (MvPolynomial.aeval z : a.unop.Ring →ₐ[k] (cycleAlgebra S).obj (op ⦋n + 1⦌))
        fac_left := SSet.boundary.hom_ext fun j => SSet.yonedaEquiv.injective ?_
        fac_right := SSet.yonedaEquiv.injective ?_ }
    · rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp]
      refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_
      exact MvPolynomial.algHom_ext fun i =>
        (congrArg ((cycleAlgebra S).map (SimplexCategory.δ j).op).hom (aeval_X z i)).trans (hzj i j)
    · rw [SSet.yonedaEquiv_comp]
      refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_
      exact MvPolynomial.algHom_ext fun i =>
        (congrArg ((cycleAlgebraMap f).app (op ⦋n + 1⦌)).hom (aeval_X z i)).trans (hz i)

include hsurj hker in
/-- An acyclic surjection gives an invertible map of functors of points. -/
theorem isInvertibleEdge_cyclePointsMap :
    ((ihom (opIndex (PolynomialAlgebraCat k))).obj
        SSet.infinityCategoryOfSpaces.{u}).IsInvertibleEdge
      ((kanPresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (cyclePointsMap f))) :=
  isInvertibleEdge_kanPresheaves _ fun a =>
    InfinityCat.isHomotopyEquivalence_of_hasLiftingProperty_boundary _
      (hasLiftingProperty_cyclePointsMap f hsurj hker a)

end SatakeTheory.RankOne.DerivedGeometry

end
