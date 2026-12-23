import Canon.Lemmas.DerivedGeometry.CorepresentedPoints
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LocalisationPush
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AffineStack.Products
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.DiscretePiZero

/-!
# Functions extend along universal maps

Let the points of a functor `X` map universally to a derived stack `F`.  A natural function on `X`,
that is a map to the affine line, gives a function on `F` with the same values at the images of the
points.

## Main results

* `DerivedGeometry.exists_isNaturalElement_of_reading`: the function.
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration

noncomputable section

namespace SatakeTheory.RankOne

/-- An edge of a nerve that is degenerate is an identity. -/
theorem CategoryTheory.nerve.exists_homEquiv_eq_eqToHom {C : Type (u + 1)} [Category.{u} C]
    {a b : (nerve C : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge a b) (h : e.edge = (nerve C).σ 0 a) :
    ∃ hab, nerve.homEquiv e = eqToHom hab := by
  obtain rfl : b = a := by
    rw [← e.tgt_eq, h]
    exact δ_comp_σ_self_apply (i := (0 : Fin 1)) a
  refine ⟨rfl, ?_⟩
  rw [show e = SSet.Edge.id b from SSet.Edge.ext h]
  exact nerve.homEquiv_id _

/-- Edges of a nerve with the same underlying simplex give the same map. -/
theorem CategoryTheory.nerve.homEquiv_comp_eqToHom {C : Type (u + 1)} [Category.{u} C]
    {a b a' b' : (nerve C : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge a b) (e' : SSet.Edge a' b')
    (h : e.edge = e'.edge) (ha : nerveEquiv a = nerveEquiv a') (hb : nerveEquiv b = nerveEquiv b') :
    nerve.homEquiv e ≫ eqToHom hb = eqToHom ha ≫ nerve.homEquiv e' := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  rw [SSet.Edge.ext h, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- An edge over a degenerate edge gives an identity of the rings of its ends. -/
theorem exists_pointMap_eq_eqToHom {Y B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
    {p : Y ⟶ B} {x y : Y _⦋0⦌} (d : SSet.Edge x y) (h : p.app _ d.edge = B.σ 0 (p.app _ x)) :
    ∃ hxy, pointMap π p d = eqToHom hxy :=
  CategoryTheory.nerve.exists_homEquiv_eq_eqToHom _
    ((congrArg (π.app (op ⦋1⦌)) h).trans (σ_naturality_apply π 0 _))

/-- Pushing an element forward from a strongly initial vertex gives a natural element along any
map. -/
theorem exists_isNaturalElement_comp {X Y B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
    (q : Y ⟶ B) (ψ : X ⟶ Y) {o : Y _⦋0⦌} (ho : IsStronglyInitial o) (x₀ : pointRing π q o) :
    ∃ r : ∀ x, pointRing π (ψ ≫ q) x, IsNaturalElement π (ψ ≫ q) r ∧
      ∀ (x : X _⦋0⦌) (d : SSet.Edge o (ψ.app _ x)), (pointMap π q d).hom x₀ = r x := by
  have hind : ∀ (y : Y _⦋0⦌) (d d' : SSet.Edge o y), pointMap π q d = pointMap π q d' :=
    fun y d d' => by
      have h := AffineOpenPoints.pointMap_comp π q
        (ho.nonempty_compStruct d (SSet.Edge.id y) d').some
      have hid : pointMap π q (SSet.Edge.id y) = 𝟙 (pointRing π q y) := by
        rw [pointMap, SSet.Edge.map_id]
        exact nerve.homEquiv_id _
      rwa [hid, Category.comp_id] at h
  refine ⟨fun x => (pointMap π q (ho.nonempty_edge _).some).hom x₀, fun {x y} d => ?_,
    fun x d => congrArg (fun f => f.hom x₀) (hind _ d _)⟩
  exact congrArg (fun f => f.hom x₀) (AffineOpenPoints.pointMap_comp π q
    (ho.nonempty_compStruct _ (d.map ψ) _).some)

/-- The rings of points lying over discrete algebras are those algebras, naturally. -/
theorem exists_pointRingIso {π : animatedAlgebras k ⟶ nerve (CommAlgCat.{u} k)}
    {c : ∀ A : CommAlgCat.{u} k, nerveEquiv (π.app (op ⦋0⦌)
        ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A))) ≅ A}
    (hc : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B),
      nerve.homEquiv ((ofAlgebraEdge k f).map π) ≫ (c B).hom =
        (c A).hom ≫ f)
    {J : Type (u + 1)} [Category.{u} J] {P : J ⥤ CommAlgCat.{u} k}
    (Φ : nerve J ⟶ animatedAlgebras k)
    (hΦ : Φ = nerveMap P ≫ animatedAlgebras.ofAlgebraFunctor k) :
    ∃ h : ∀ t : J, pointRing π Φ (nerveEquiv.symm t) =
        nerveEquiv (π.app (op ⦋0⦌)
          ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm (P.obj t)))),
      ∀ {t t' : J} (f : t ⟶ t'),
        pointMap π Φ (nerve.edgeMk f) ≫ eqToHom (h t') ≫ (c (P.obj t')).hom =
          (eqToHom (h t) ≫ (c (P.obj t)).hom) ≫ P.map f := by
  subst hΦ
  refine ⟨fun t => congrArg (fun x => nerveEquiv (π.app (op ⦋0⦌)
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) x))) (ComposableArrows.ext₀ rfl),
    fun {t t'} f => ?_⟩
  rw [Category.assoc, ← hc (P.map f), ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ (c (P.obj t')).hom) (CategoryTheory.nerve.homEquiv_comp_eqToHom _ _ ?_ _ _)
  exact congrArg (fun z => π.app (op ⦋1⦌)
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) z))
      (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- **A function on points extends along a universal map**, for any reading of the algebras of
discrete algebras. -/
theorem exists_isNaturalElement_of_reading [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {π : animatedAlgebras k ⟶ nerve (CommAlgCat.{u} k)}
    {c : ∀ A : CommAlgCat.{u} k, nerveEquiv (π.app (op ⦋0⦌)
        ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A))) ≅ A}
    (hc : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B),
      nerve.homEquiv ((ofAlgebraEdge k f).map π) ≫ (c B).hom = (c A).hom ≫ f)
    {X : CommAlgCat.{u} k ⥤ Type u} {a : ∀ R, X.obj R → R}
    (ha : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (x : X.obj R),
      f.hom (a R x) = a S (X.map f x))
    {F : Over (animatedAlgebras k)} {η : (ClassicalPrestack.ofFunctor X).animatedPoints ⟶ F}
    (hη : IsUniversalMapTo IsDerivedStack η) :
    ∃ (r : ∀ x : F.left _⦋0⦌, pointRing π F.hom x)
      (h : ∀ t : X.Elements, pointRing π (η.left ≫ F.hom) (nerveEquiv.symm t) =
        nerveEquiv (π.app (op ⦋0⦌)
          ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm t.1)))),
      IsNaturalElement π F.hom r ∧
      ∀ t, (eqToHom (h t) ≫ (c t.1).hom).hom (r (η.left.app (op ⦋0⦌) (nerveEquiv.symm t))) =
        a t.1 t.2 := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨hF, -⟩ := exists_pointRingIso hc (η.left ≫ F.hom) (Over.w η)
  -- the affine line
  let A : CommAlgCat.{u} k := CommAlgCat.of k (Polynomial k)
  let L := ClassicalPrestack.ofFunctor (coyoneda.obj (op A))
  let o : L.obj := (coyoneda.obj (op A)).elementsMk A (𝟙 A)
  have ho : IsInitial o := IsInitial.ofUniqueHom
    (fun b ↦ CategoryOfElements.homMk _ b b.2 (Category.id_comp (obj := CommAlgCat.{u} k) b.2))
    fun b f ↦ CategoryOfElements.ext _ _ _
      ((Category.id_comp (obj := CommAlgCat.{u} k) f.val).symm.trans f.2)
  have hL := Prestack.isDerivedStack_spec hT ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (L.p.obj o)))
  obtain ⟨ηA, hηA, -⟩ := L.exists_isUniversalMapTo_spec ho IsDerivedStack hL
  let τ : X ⟶ coyoneda.obj (op A) :=
    { app := fun R => TypeCat.ofHom fun x => CommAlgCat.ofHom (Polynomial.aeval (a R x))
      naturality := fun R S f => by
        ext x
        refine CommAlgCat.hom_ext (Polynomial.algHom_ext ?_)
        change Polynomial.aeval (a S (X.map f x)) Polynomial.X =
          f.hom (Polynomial.aeval (a R x) Polynomial.X)
        rw [Polynomial.aeval_X, Polynomial.aeval_X, ha] }
  let g := ClassicalPrestack.animatedPointsMap (ClassicalPrestack.ofFunctorMap τ) ≫ ηA
  let Sp := (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (L.p.obj o)))).obj
  obtain ⟨ψ, hψ⟩ := (hη.2.2 Sp hL.1 hL).exists_comp_areNaturallyEquivalentOver hL.1 g
  obtain ⟨K, K₀, K₁, hK, -⟩ := hψ.exists_invertibleTransformation
  have : InnerFibration Sp.hom := hL.1.innerFibration
  have : Quasicategory Sp.left := quasicategory_of_innerFibration Sp.hom
  let o' := ηA.left.app (op ⦋0⦌) (nerveEquiv.symm o)
  have ho' : IsStronglyInitial o' :=
    (congrArg IsStronglyInitial hηA).mpr (AffineOpenPoints.isStronglyInitial_identityPoint _)
  obtain ⟨hA, natA⟩ := exists_pointRingIso hc (ηA.left ≫ Sp.hom) (Over.w ηA)
  let eA := eqToIso (hA o) ≪≫ c o.1
  let x₀ : pointRing π Sp.hom o' := eA.inv.hom Polynomial.X
  suffices key : ∀ q : F.left ⟶ animatedAlgebras k, q = ψ.left ≫ Sp.hom →
      ∀ hq : ∀ t : X.Elements, pointRing π (η.left ≫ q) (nerveEquiv.symm t) =
        nerveEquiv (π.app (op ⦋0⦌)
          ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm t.1))),
      ∃ r : ∀ x : F.left _⦋0⦌, pointRing π q x, IsNaturalElement π q r ∧
        ∀ t, (eqToHom (hq t) ≫ (c t.1).hom).hom
          (r (η.left.app (op ⦋0⦌) (nerveEquiv.symm t))) = a t.1 t.2 by
    obtain ⟨r, hr, hre⟩ := key F.hom (Over.w ψ).symm hF
    exact ⟨r, hF, hr, hre⟩
  rintro _ rfl hq
  obtain ⟨r, hr, hrd⟩ := exists_isNaturalElement_comp π Sp.hom ψ.left ho' x₀
  refine ⟨r, hr, fun t => ?_⟩
  let t' := (ClassicalPrestack.ofFunctorMap τ).toFunctor.obj t
  let m := ho.to t'
  have hm : m.1 = CommAlgCat.ofHom (Polynomial.aeval (a t.1 t.2)) :=
    (Category.id_comp (obj := CommAlgCat.{u} k) m.1).symm.trans m.2
  let β : SSet.Edge ((η ≫ ψ).left.app (op ⦋0⦌) (nerveEquiv.symm t))
      (g.left.app (op ⦋0⦌) (nerveEquiv.symm t)) :=
      InfinityCat.componentEdge K K₀ K₁ (nerveEquiv.symm t)
  obtain ⟨hxy, hβ⟩ := exists_pointMap_eq_eqToHom π (p := Sp.hom) β
    ((congrArg (Sp.hom.app _) (component_eq_app_σ K (nerveEquiv.symm t)).symm).trans
      (app_component_eq hK (nerveEquiv.symm t)))
  let γ : SSet.Edge o' (g.left.app (op ⦋0⦌) (nerveEquiv.symm t)) :=
    ((nerve.edgeMk m).map ηA.left).ofEq rfl
      (congrArg (ηA.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  let δ : SSet.Edge o' ((η ≫ ψ).left.app (op ⦋0⦌) (nerveEquiv.symm t)) :=
    (ho'.nonempty_edge _).some
  have hγ := AffineOpenPoints.pointMap_comp π Sp.hom (ho'.nonempty_compStruct δ β γ).some
  have hend : pointMap π Sp.hom β ≫ eqToHom (hA t') ≫ (c t.1).hom =
      eqToHom (hq t) ≫ (c t.1).hom := by
    rw [hβ]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (c t.1).hom) (eqToHom_trans _ _))
  have hγ' : pointMap π Sp.hom δ ≫ eqToHom (hq t) ≫ (c t.1).hom = eA.hom ≫ m.1 := by
    refine (congrArg (pointMap π Sp.hom δ ≫ ·) hend).symm.trans ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ eqToHom (hA t') ≫ (c t.1).hom) hγ)).trans ?_
    exact natA m
  refine ((congrArg (eqToHom (hq t) ≫ (c t.1).hom).hom (hrd _ δ)).symm).trans ?_
  refine (congrArg (fun f => f.hom x₀) hγ').trans ?_
  change m.1.hom (eA.hom.hom (eA.inv.hom (Polynomial.X : Polynomial k))) = _
  rw [show eA.hom.hom (eA.inv.hom (Polynomial.X : Polynomial k)) =
    (Polynomial.X : Polynomial k) from
    congrArg (fun f => f.hom (Polynomial.X : Polynomial k)) eA.inv_hom_id]
  exact (congrArg (fun f : A ⟶ t.1 => f.hom (Polynomial.X : Polynomial k)) hm).trans
    (Polynomial.aeval_X _)

end SatakeTheory.RankOne.DerivedGeometry
