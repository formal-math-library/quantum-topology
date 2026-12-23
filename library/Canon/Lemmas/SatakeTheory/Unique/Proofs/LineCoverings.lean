import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.LineBundleTrivialisation
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductPoints
import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.ComponentEquivalence
import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.Proofs.StackSheaves
import Canon.Lemmas.SatakeTheory.Unique.ResolvedLifts

/-!
# Line bundles are trivial over étale coverings

Let `T` be a sheaf on a stack `S` such that maps to `S` are determined by the pullback of `T`, and
let the base point go to a component of `S` where `T` is trivial.  A map to `S` that pulls `T` back
to a line bundle carries every point over an ordinary algebra to this component, after a faithfully
flat étale extension: the line bundle is trivial near every prime, and a finite product of
localisations lies in a component if its factors do.

## Main results

* `SatakeTheory.mem_componentSet_of_value`: points with a trivial value lie in the component.
* `SatakeTheory.exists_etale_mem_componentSet`: all points do over étale coverings.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityCat.Operators MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.PerfectStacks
  LanglandsSpectral.LineBundleMaps

namespace SatakeTheory

section Product

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A point joined to the factors of a point over a finite product is joined to it. -/
theorem nonempty_edge_of_bijective {P : SSet.{u + 1}} [Quasicategory P] {p : P ⟶ animatedAlgebras k}
    (hp : leftFibrations p) (hP : PreservesFiniteProductsOfPoints (Over.mk p)) {y : DiscretePoint p}
    {x : Fin n → DiscretePoint p} (e : ∀ i, Edge y.pt (x i).pt) (φ : ∀ i, y.R ⟶ (x i).R)
    (hφ : ∀ i, DiscretePoint.hom (e i) = φ i)
    (hy : Function.Bijective fun (a : y.R) i => (φ i).hom a) {v : P _⦋0⦌} {R₀ : CommAlgCat.{u} k}
    (hv : p.app (op ⦋0⦌) v = discreteVertex R₀) (h : ∀ i, Nonempty (Edge v (x i).pt)) :
    Nonempty (Edge v y.pt) := by
  obtain rfl : (fun i => DiscretePoint.hom (e i)) = φ := funext hφ
  obtain ⟨g, -⟩ := DiscretePoint.exists_edge_comp hp hP e hy ⟨v, R₀, hv⟩ fun i => (h i).some
  exact ⟨g⟩

/-- A point over a finite product of ordinary algebras lies in a component if its factors do. -/
theorem mem_componentSet_of_bijective {S : Over (animatedAlgebras k : SSet.{u + 1})}
    (hS : IsDerivedStack S) {J : Type (u + 1)} [Category.{u} J] {D : J ⥤ CommAlgCat.{u} k}
    {f : nerve J ⟶ S.left} (hf : f ≫ S.hom = nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k)
    {b : J} {c : Fin n → J} (m : ∀ i, b ⟶ c i)
    (hm : Function.Bijective fun (a : D.obj b) i => (D.map (m i)).hom a) {v : S.left _⦋0⦌}
    {R₀ : CommAlgCat.{u} k} (hv : S.hom.app (op ⦋0⦌) v = discreteVertex R₀)
    (h : ∀ i, f.app (op ⦋0⦌) (nerveEquiv.symm (c i)) ∈ componentSet S v) :
    f.app (op ⦋0⦌) (nerveEquiv.symm b) ∈ componentSet S v := by
  have := animatedAlgebras.quasicategory k
  have := hS.1.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  have h₀ : ∀ a, S.hom.app (op ⦋0⦌) (f.app (op ⦋0⦌) (nerveEquiv.symm a)) =
      discreteVertex (D.obj a) := fun a => by
    have e : (nerveMap D).app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm (D.obj a) :=
      ComposableArrows.ext₀ rfl
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) (nerveEquiv.symm a)).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) e)
  have h₁ : ∀ i, S.hom.app (op ⦋1⦌) (f.app (op ⦋1⦌) (nerve.edgeMk (m i)).edge) =
      (discreteEdge (D.map (m i))).edge := fun i => by
    have e : (nerveMap D).app (op ⦋1⦌) (nerve.edgeMk (m i)).edge =
        (nerve.edgeMk (D.map (m i))).edge :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋1⦌))
      (nerve.edgeMk (m i)).edge).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)) e)
  let x : J → DiscretePoint S.hom := fun a => ⟨_, D.obj a, h₀ a⟩
  exact nonempty_edge_of_bijective hS.1 hS.2.1 (y := x b) (x := fun i => x (c i))
    (fun i => (nerve.edgeMk (m i)).map f) (fun i => D.map (m i))
    (fun i => DiscretePoint.hom_eq_of_edge (x := x b) (y := x (c i)) (h₁ i)) hm hv h

end Product

section Resolution

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k} {I : Type (u + 1)}
  [Category.{u} I] {D : I ⥤ CommAlgCat.{u} k} {x : nerve I ⟶ Y.points}
  {s : nerve I ⟶ (dgPoints Y : SSet.{u + 1})} (hs : IsResolvedLift (nerveMap D) x s)
include hs

/-- The algebra of a lift at an object is the resolution. -/
theorem IsResolvedLift.algebra_vertex (b : I) :
    (dgPoints.algebra Y).app (op ⦋0⦌) (s.app (op ⦋0⦌) (nerveEquiv.symm b)) =
      algebraVertex (resolvedObj k (D.obj b)) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋0⦌)) (nerveEquiv.symm b)
  have e : (nerveMap (D ⋙ resolvedSemifree k)).app (op ⦋0⦌) (nerveEquiv.symm b) =
      nerveEquiv.symm (resolvedObj k (D.obj b)) := ComposableArrows.ext₀ rfl
  exact h.trans (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌)) e)

/-- The map of algebras of a lift at a map is that of the resolutions. -/
theorem IsResolvedLift.algebra_edge {a b : I} (m : a ⟶ b) :
    (dgPoints.algebra Y).app (op ⦋1⦌) ((nerve.edgeMk m).map s).edge =
      (algebraEdge (R := resolvedObj k (D.obj a)) (S := resolvedObj k (D.obj b))
        (resolutionMap ((degreeZeroAlgebras k).map (D.map m)))).edge := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋1⦌)) (nerve.edgeMk m).edge
  have e : (nerveMap (D ⋙ resolvedSemifree k)).app (op ⦋1⦌) (nerve.edgeMk m).edge =
      (nerve.edgeMk ((resolvedSemifree k).map (D.map m))).edge :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact h.trans (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)) e)

end Resolution

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- Sheaves with isomorphic values at the image of an initial dg point have one pullback. -/
theorem pullbackClass_eq_of_value {V Y : Prestack k} (t : V ⟶ Y)
    {w : (dgPoints V : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
    {z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hz : (dgPointsMap t).app _ w = z)
    (hY : IsSymmetricMonoidal (qcohProj Y)) {L M : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (i : (evaluationColours hY z).obj (homotopyClass hY L) ≅
      (evaluationColours hY z).obj (homotopyClass hY M)) :
    pullbackClass t (sheafClass L) = pullbackClass t (sheafClass M) := by
  obtain ⟨S, hS⟩ : ∃ S, (dgPoints.algebra V).app _ w = algebraVertex S :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have hS' : (dgPoints.algebra Y).app _ z = algebraVertex S := hz ▸ hS
  let LC := underlyingToColours (qcohTensorCategory Y hY)
  have : LC.IsEquivalence := isEquivalence_underlyingToColours _
  let P := (hoFunctor.map (Prestack.pointValue hS)).toFunctor
  have : P.IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map
    (Prestack.isEquivalence_pointValue (isCoCartesianFibration_moduleFamilyProj k) hS hw)
  obtain ⟨K, -, ⟨eK⟩, -⟩ := exists_pointFunctor_iso hY hS'
  let P' := (hoFunctor.map (Prestack.pointValue hS')).toFunctor
  have h₁ : ∀ N : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      Nonempty (P'.obj (hoObj N) ≅ (pointFunctor hY hS').obj (homotopyClass hY N)) := fun N =>
    ⟨P'.mapIso (LC.asEquivalence.unitIso.app _)⟩
  have h₂ : ∀ N : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      P.obj (hoObj ((underlyingPullback t).app (op ⦋0⦌) N)) = P'.obj (hoObj N) := fun N => by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (underlyingPullback_comp_pointValue t hS hz hS') (op ⦋0⦌)) N
    have h' : (Prestack.pointValue hS).app (op ⦋0⦌) ((underlyingPullback t).app (op ⦋0⦌) N) =
        (Prestack.pointValue hS').app (op ⦋0⦌) N := h
    exact congrArg hoObj h'
  obtain ⟨a⟩ := h₁ L
  obtain ⟨b⟩ := h₁ M
  rw [pullbackClass_sheafClass, pullbackClass_sheafClass]
  exact sheafClass_eq_iff.2 ⟨P.preimageIso (eqToIso (h₂ L) ≪≫ a ≪≫ (eK.symm.app _) ≪≫
    K.mapIso i ≪≫ eK.app _ ≪≫ b.symm ≪≫ eqToIso (h₂ M).symm)⟩

/-- Every dg point is the image of an initial dg point of an affine prestack. -/
theorem exists_initial_dgPoint {Y : Prestack k} (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ Y)
      (w : (dgPoints (Spec A) : SSet.{u + 1}) _⦋0⦌),
        IsStronglyInitial w ∧ (dgPointsMap t).app (op ⦋0⦌) w = z := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨⟨x, R⟩, hy⟩ := z
  let A := (toAnimated k).app (op ⦋0⦌) R
  obtain ⟨f, hf, hfx⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Y.property
    (Spec A).proj (HomInitial.isStronglyInitial_identity A) x
    (hy.trans (Spec.proj_identityPoint A).symm)
  exact ⟨A, ObjectProperty.homMk (Over.homMk f hf),
    ⟨(Spec.identityPoint A, R), Spec.proj_identityPoint A⟩,
    isStronglyInitial_dgPoint_of_point (isEquivalence_toAnimated k) _
      (HomInitial.isStronglyInitial_identity A), Subtype.ext (Prod.ext hfx rfl)⟩

variable {S : Prestack k} {T : (QCoh S : SSet.{u + 1}) _⦋0⦌}
  (hT : ∀ {Y : Prestack k} (ψ ψ' : Y ⟶ S),
    pullbackClass ψ (sheafClass T) = pullbackClass ψ' (sheafClass T) →
      AreNaturallyEquivalentOver S.proj (Hom.points ψ) (Hom.points ψ'))
  {τ : point k ⟶ S} (hτ : pullbackClass τ (sheafClass T) = 1) {v : S.points _⦋0⦌}
  (hv : ∀ y, (Hom.points τ).app (op ⦋0⦌) y ∈ componentSet S.obj v) {Y : Prestack k} {ψ : Y ⟶ S}
  {L : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hψ : pullbackClass ψ (sheafClass T) = sheafClass L)
include hT hτ hv hψ

/-- A map that pulls the tautological sheaf back to `L` carries the dg points with trivial values of
`L` to the component of the free module. -/
theorem mem_componentSet_of_value (hY : IsSymmetricMonoidal (qcohProj Y))
    {z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (i : 𝟙_ _ ≅ (evaluationColours hY z).obj (homotopyClass hY L)) :
    (Hom.points ψ).app (op ⦋0⦌) z.1.1 ∈ componentSet S.obj v := by
  have := animatedAlgebras.quasicategory k
  have := S.property.innerFibration
  have : Quasicategory S.obj.left := quasicategory_of_innerFibration S.obj.hom
  obtain ⟨A, t, w, hw, rfl⟩ := exists_initial_dgPoint z
  obtain ⟨io⟩ : Nonempty (homotopyClass hY (structureSheaf Y) ≅ 𝟙_ _) :=
    nonempty_iso_unit_of_isTensorOf (C := qcohTensorCategory Y hY)
      ((congrArg (fun v => IsTensorOf (qcohProj Y) v _) (funext fun i => i.elim0)).mp
        ((isUnitVertex_structureSheaf Y).isTensorOf_const hY.isCoCartesianFibration 0))
      (underlyingColour (C := qcohTensorCategory Y hY) (structureSheaf Y)).2
  have h := pullbackClass_eq_of_value t hw rfl hY (i.symm ≪≫
    Functor.Monoidal.εIso (evaluationColours hY _) ≪≫ (evaluationColours hY _).mapIso io.symm)
  rw [sheafClass_structureSheaf, map_one, ← hψ, pullbackClass_pullbackClass,
    ← map_one (pullbackClass (toPoint (Spec A))), ← hτ, pullbackClass_pullbackClass] at h
  have hst := hT _ _ h
  obtain ⟨a, -⟩ := (CatTransfer.areNaturallyEquivalentOver_symm
    (leftFibrations.isCoCartesianFibration S.property) hst).areNaturallyEquivalent.exists_edge w.1.1
  obtain ⟨b⟩ := hv ((Hom.points (toPoint (Spec A))).app _ w.1.1)
  exact ⟨(InfinityCat.exists_compStruct b a).choose⟩

/-- **Near each prime a line bundle is trivial**: a map that pulls the tautological sheaf back to a
line bundle carries the points over ordinary algebras where some function outside the prime is
invertible to the component of the free module. -/
theorem exists_forall_mem_componentSet (hL : IsLineBundle Y L) {I : Type (u + 1)} [Category.{u} I]
    {D : I ⥤ CommAlgCat.{u} k} {x : nerve I ⟶ Y.points}
    (hx : x ≫ Y.proj = nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k) (a : I)
    (q : Ideal (D.obj a)) [q.IsPrime] :
    ∃ f ∉ q, ∀ {b : I} (m : a ⟶ b), IsUnit ((D.map m).hom f) →
      (Hom.points ψ).app (op ⦋0⦌) (x.app (op ⦋0⦌) (nerveEquiv.symm b)) ∈ componentSet S.obj v := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have := S.property.innerFibration
  have : Quasicategory S.obj.left := quasicategory_of_innerFibration S.obj.hom
  have hY := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y
  obtain ⟨s, hs⟩ := exists_isResolvedLift hx
  let α := resolvedZeroHomologyEquiv (D.obj a)
  have : (q.comap α.toRingHom).IsPrime := Ideal.IsPrime.comap α.toRingHom (hK := ‹q.IsPrime›)
  obtain ⟨f, hf, hfz⟩ := exists_forall_nonempty_value_iso_unit hY (hs.algebra_vertex a) hL
    (q.comap α.toRingHom)
  refine ⟨α f, hf, fun {b} m hu => ?_⟩
  obtain ⟨i⟩ := hfz (hs.algebra_vertex b) _ ((nerve.edgeMk m).map s) (hs.algebra_edge m)
    ((isUnit_map_iff (resolvedZeroHomologyEquiv (D.obj b)) _).1
      ((resolvedZeroHomologyEquiv_natural _ f).symm ▸ hu))
  obtain ⟨c⟩ := mem_componentSet_of_value hT hτ hv hψ hY i
  obtain ⟨d, -⟩ := hs.areNaturallyEquivalent.symm.exists_edge (nerveEquiv.symm b)
  exact ⟨(InfinityCat.exists_compStruct c (d.map (Hom.points ψ))).choose⟩

/-- **Line bundles are trivial over étale coverings**: a map that pulls the tautological sheaf back
to a line bundle carries every point over an ordinary algebra to the component of the free module,
over a faithfully flat étale algebra. -/
theorem exists_etale_mem_componentSet (hS : IsDerivedStack S.obj) {R₀ : CommAlgCat.{u} k}
    (hv₀ : S.proj.app (op ⦋0⦌) v = discreteVertex R₀) (hL : IsLineBundle Y L)
    {F : CommAlgCat.{u} k ⥤ Type u} (x : (ClassicalPrestack.ofFunctor F).animatedPoints ⟶ Y.obj)
    {R : CommAlgCat.{u} k} (y : F.obj R) :
    ∃ (R' : CommAlgCat.{u} k) (g : R ⟶ R'), g.hom.toRingHom.Etale ∧
      g.hom.toRingHom.FaithfullyFlat ∧ (x ≫ ψ.hom).left.app (op ⦋0⦌)
        (nerveEquiv.symm (F.elementsMk R' (F.map g y))) ∈ componentSet S.obj v := by
  have hx : x.left ≫ Y.proj = nerveMap (CategoryOfElements.π F) ≫
      animatedAlgebras.ofAlgebraFunctor k := Over.w x
  let P : Set R := {f | ∀ {b : F.Elements} (m : F.elementsMk R y ⟶ b), IsUnit (m.1.hom f) →
    (x ≫ ψ.hom).left.app (op ⦋0⦌) (nerveEquiv.symm b) ∈ componentSet S.obj v}
  have hP : Ideal.span P = ⊤ := by
    by_contra h
    obtain ⟨q, hq, hPq⟩ := Ideal.exists_le_maximal _ h
    let q' : Ideal ((CategoryOfElements.π F).obj (F.elementsMk R y)) := q
    have : q'.IsPrime := hq.isPrime
    obtain ⟨f, hf, hfP⟩ := exists_forall_mem_componentSet hT hτ hv hψ hL hx (F.elementsMk R y) q'
    exact hf (hPq (Ideal.subset_span fun m hu => hfP m hu))
  obtain ⟨t, htP, ht⟩ := (Ideal.span_eq_top_iff_finite _).1 hP
  let f : Fin t.card → R := fun i => t.equivFin.symm i
  have hf : Ideal.span (Set.range f) = ⊤ := by
    rw [← ht]
    refine congrArg Ideal.span (Set.ext fun a => ⟨?_, fun ha => ⟨t.equivFin ⟨a, ha⟩, by simp [f]⟩⟩)
    rintro ⟨i, rfl⟩
    exact (t.equivFin.symm i).2
  let R' : CommAlgCat.{u} k := .of k (∀ i, Localization.Away (f i))
  let g : R ⟶ R' := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R R')
  let π : ∀ i, R' ⟶ .of k (Localization.Away (f i)) := fun i =>
    CommAlgCat.ofHom (Pi.evalAlgHom k _ i)
  have hF : g.hom.toRingHom.FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.2 (Module.FaithfullyFlat.pi_away _ hf)
  have hE : g.hom.toRingHom.Etale := RingHom.etale_algebraMap.2 inferInstance
  refine ⟨R', g, hE, hF, ?_⟩
  refine mem_componentSet_of_bijective hS (D := CategoryOfElements.π F) (Over.w (x ≫ ψ.hom))
    (c := fun i => F.elementsMk _ (F.map (π i) (F.map g y))) (fun i => ⟨π i, rfl⟩)
    Function.bijective_id hv₀ fun i => ?_
  exact htP (t.equivFin.symm i).2 ⟨g ≫ π i, Functor.map_comp_apply F g (π i) y⟩
    (IsLocalization.Away.algebraMap_isUnit (f i))

end SatakeTheory

end
