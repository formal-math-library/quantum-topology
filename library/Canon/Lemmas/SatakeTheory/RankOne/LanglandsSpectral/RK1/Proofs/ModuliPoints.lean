import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.IndexSections
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.StackPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.TerminalPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.TrivialValues
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.DiscreteDeformations

/-!
# The stack of the moduli of rigidified bundles on ordinary algebras

Let a torsor on `X × S` with a connection along `X` and a point over the section along `p` be
terminal among such, `X` a smooth projective curve, and `Q` the stack of `S`.  A map of `Q` to
the rigidified local systems of rank one that lifts the classifying map of the family is a weak
equivalence on the points over every ordinary algebra.

## Main results

* `LanglandsSpectral.fibreMap_app_nerveFiberToPullback`
* `LanglandsSpectral.isWeakEquivalence_overFibreMap_moduliMap`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  InfinityCat InfinityCat.mappingFibration SatakeTheory.RankOne.InfinityCat.mappingFibration
open InfinityCat.mapOver (fibrePushforward)
open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement DeRhamCrystal HopfAlgebra
  HopfAlgebra.AffineTorsor SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures
open SatakeTheory.RankOne.LanglandsStatement.PointedPoints (vertex)
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open SSet (overFibreMap)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

/-- A lift of a map up to equivalence over the base pushes classes of fibres forward as it. -/
theorem mapπ₀_fibrePushforward_lift {A B : SSet.{u}} {w : A ⟶ B} {P P' : Over A}
    {F₁ F₂ F : Over B} {v : A _⦋0⦌} {b : B _⦋0⦌} (hb : w.app _ v = b) (n : P' ⟶ P)
    (f : Over.mk (P.hom ≫ w) ⟶ F) (i : Over.mk (P'.hom ≫ w) ⟶ F₁) (a : F₁ ⟶ F₂) (g : F₂ ⟶ F)
    (h : AreNaturallyEquivalentOver F.hom (i ≫ a ≫ g).left (n.left ≫ f.left))
    (x : SSet.π₀ (pullback P'.hom (SSet.const (X := Δ[0]) v))) :
    SSet.mapπ₀ (overFibreMap g b)
        (SSet.mapπ₀ (fibrePushforward (P := P') i.left (Over.w i) hb ≫ overFibreMap a b) x) =
      SSet.mapπ₀ (fibrePushforward (P := P) f.left (Over.w f) hb)
        (SSet.mapπ₀ (overFibreMap n v) x) := by
  let f' : Over.mk (P'.hom ≫ w) ⟶ F := Over.homMk (n.left ≫ f.left) ((Category.assoc _ _ _).trans
    ((congrArg (n.left ≫ ·) (Over.w f)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ w) (Over.w n)))))
  have h₁ : (fibrePushforward (P := P') i.left (Over.w i) hb ≫ overFibreMap a b) ≫
        overFibreMap g b = fibrePushforward (P := P') (i ≫ a ≫ g).left (Over.w (i ≫ a ≫ g)) hb := by
    rw [fibrePushforward_comp_overFibreMap, fibrePushforward_comp_overFibreMap]
    congr 1
  have h₂ := mapπ₀_fibrePushforward_eq (P := P') hb (i ≫ a ≫ g) f' h
  have h₃ : fibrePushforward (P := P') f'.left (Over.w f') hb =
      overFibreMap n v ≫ fibrePushforward (P := P) f.left (Over.w f) hb :=
    (overFibreMap_comp_fibrePushforward hb n f.left (Over.w f)).symm
  rw [← SSet.mapπ₀_comp_apply, h₁, h₂, h₃, SSet.mapπ₀_comp_apply]

/-- A functor over the base carries the points of the strict fibres. -/
theorem fibreMap_app_nerveFiberToPullback {D D' I : Type u} [Category.{v} D] [Category.{v} D']
    [Category.{v} I] {p : D ⥤ I} {r : D' ⥤ I} (F : D ⥤ D')
    (h : nerveMap F ≫ nerveMap r = nerveMap p) {i : I} (a : p.Fiber i)
    (hF : r.obj (F.obj a.1) = i) :
    (overFibreMap (Over.homMk (U := Over.mk (nerveMap p)) (V := Over.mk (nerveMap r))
        (nerveMap F) h)
        (nerveEquiv.symm i)).app (op ⦋0⦌)
      ((nerveFiberToPullback p i).app (op ⦋0⦌) (nerveEquiv.symm a)) =
    (nerveFiberToPullback r i).app (op ⦋0⦌) (nerveEquiv.symm (Functor.Fiber.mk hF)) := by
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
  refine congrArg SSet.yonedaEquiv.symm ?_
  have hp : nerveFiberToPullback p i ≫ pullback.fst _ _ =
      nerveMap Functor.Fiber.fiberInclusion := pullback.lift_fst _ _ _
  have hr : nerveFiberToPullback r i ≫ pullback.fst _ _ =
      nerveMap Functor.Fiber.fiberInclusion := pullback.lift_fst _ _ _
  let n := Over.homMk (U := Over.mk (nerveMap p)) (V := Over.mk (nerveMap r)) (nerveMap F) h
  have hn : overFibreMap n (nerveEquiv.symm i) ≫
      pullback.fst (nerveMap r) (SSet.const (X := Δ[0]) (nerveEquiv.symm i)) =
        pullback.fst _ _ ≫ nerveMap F := pullback.lift_fst _ _ _
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hn (op ⦋0⦌)) _).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) _).symm
  refine (congrArg ((nerveMap F).app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app hp (op ⦋0⦌)) _)).trans ?_
  exact ComposableArrows.ext₀ rfl

/-- A map in a strict fibre lies over the identification of its ends. -/
theorem map_eq_eqToHom_of_fiberHom {D I : Type*} [Category D] [Category I] {r : D ⥤ I} {i : I}
    {A A' : r.Fiber i} (m : A ⟶ A') : r.map m.1 = eqToHom (A.2.trans A'.2.symm) := by
  have := m.2
  exact (IsHomLift.fac' r (𝟙 i) m.1).trans (by simp)

/-- A point of a fibre whose image has the class of a point `y` has image equivalent to `y`. -/
theorem areNaturallyEquivalentOver_of_mapπ₀_fibrePushforward_eq {A B : SSet.{u}} {w : A ⟶ B}
    {P : Over A} {L F : Over B} [SSet.Quasicategory B] (hF : SSet.leftFibrations F.hom)
    {v : A _⦋0⦌} {b : B _⦋0⦌} (hb : w.app _ v = b) (f : Over.mk (P.hom ≫ w) ⟶ L) (g : L ⟶ F)
    (x : (pullback P.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌)
    (y : Δ[0] ⟶ pullback F.hom (SSet.const (X := Δ[0]) b))
    (h : SSet.mapπ₀ (overFibreMap g b)
        (SSet.mapπ₀ (fibrePushforward (P := P) f.left (Over.w f) hb) (SSet.π₀.mk x)) =
      SSet.π₀.mk (SSet.yonedaEquiv y)) :
    AreNaturallyEquivalentOver F.hom
      (SSet.const (X := Δ[0]) ((pullback.fst P.hom _).app _ x) ≫ (f ≫ g).left)
      (y ≫ pullback.fst _ _) := by
  have := kanComplex_fibre_of_leftFibration hF b
  rw [← SSet.mapπ₀_comp_apply, SSet.mapπ₀_mk] at h
  let z := SSet.const (X := Δ[0]) x ≫
    (fibrePushforward (P := P) f.left (Over.w f) hb ≫ overFibreMap g b)
  have hz := areNaturallyEquivalentOver_of_π₀_eq hF b (x := z) (y := y)
    (Eq.trans (congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).trans
      (congrArg (ConcreteCategory.hom ((fibrePushforward (P := P) f.left (Over.w f) hb ≫
        overFibreMap g b).app (op ⦋0⦌))) (SSet.yonedaEquiv_const x)))) h)
  refine (congrArg (fun t => AreNaturallyEquivalentOver F.hom t (y ≫ pullback.fst _ _)) ?_).mp hz
  rw [← SSet.const_comp]
  simp only [z, Category.assoc]
  refine congrArg (SSet.const x ≫ ·) ?_
  exact ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
    (pullback.lift_fst_assoc _ _ _ _)).trans (Category.assoc _ _ _)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {S : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor (multiplicativeGroup k) (X ⊗ S)} {c : P.ConnectionAlongFst} {σ : S ⟶ P.tot}
  (hσ : σ ≫ P.proj = sectionAlong p S)
  (hterm : ∀ (T : Over (Spec (CommRingCat.of k)))
    (Q : SchemeTorsor (multiplicativeGroup k) (X ⊗ T))
    (c' : Q.ConnectionAlongFst) (σ' : T ⟶ Q.tot), σ' ≫ Q.proj = sectionAlong p T →
    ∃! h : T ⟶ S, ∃! m : SchemeTorsor.MapOver (X ◁ h) Q P,
      m.Commutes (firstOver X ◁ h) (whisker_exchange (firstSnd X) h)
        (whisker_exchange (firstFst X) h) c'.iso c.iso ∧ σ' ≫ m.hom = h ≫ σ)
  {Z : Prestack k} {η : classifyingPoints k (LaurentPolynomial k) ⟶ Z.obj}
  {ψ : (ClassicalPrestack.torsors k (LaurentPolynomial k)).animatedPoints ⟶ Z.obj}
  (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj)
  {ρ : SSet.ArrowRetraction.arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶
    (schemeDeRham X).obj.left}
  {hρ : ρ ≫ (schemeDeRham X).obj.hom =
    SSet.ArrowRetraction.arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {B : ObjectProperty (LocalSystemPoint X (multiplicativeGroup k))} (hB : ∀ A, B A)
  {f : Over.mk (nerveMap (propertyAlgebras B) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X Z).obj}
  {Q : Over (animatedAlgebras k : SSet.{u + 1})} {ι : (schemeOrdinaryPoints k).obj S ⟶ Q}
  {a : Q ⟶ pathFibreProduct (evalSection (LanglandsStatement.pointSection p) Z.obj) e}

include hσ hterm in
/-- **The moduli are the rigidified local systems over ordinary algebras.** -/
theorem isWeakEquivalence_overFibreMap_moduliMap
    (hρc : SSet.ArrowRetraction.constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    (hψη : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k (LaurentPolynomial k)) ≫ ψ).left
      η.left)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence (torsorValue A ψ))
    (he : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k k))) =
        η.left.app (op ⦋0⦌) (trivialTorsor k (LaurentPolynomial k)))
    (hf : IsClassifyingFamily (propertyAlgebras B) (ReductionPoint.forget X) ψ ρ hρ
      (LanglandsStatement.classicalPointsMap X) (propertyTorsors B) f)
    (hfR : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence (familyAt (propertyAlgebras B) R
      Functor.Fiber.fiberInclusion Functor.Fiber.fiberInclusion_comp_eq_const f))
    (hι : SSet.IsUniversalMapTo IsDerivedStack ι)
    (ha : AreNaturallyEquivalentOver (localSystems X Z).obj.hom
      (ι ≫ a ≫ pathFibreProduct.fst (evalSection (LanglandsStatement.pointSection p) Z.obj) e).left
      (nerveMap (B.lift (pullbackPoints P c) fun _ => hB _) ≫ f.left))
    (R : CommAlgCat.{u} k) :
    HigherCat.IsWeakEquivalence (overFibreMap a (vertex R)) := by
  have := animatedAlgebras.quasicategory k
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  let π := CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj S)
  let r := propertyAlgebras B
  let F : SchemePoint S ⥤ B.FullSubcategory := B.lift (pullbackPoints P c) fun _ => hB _
  let ev := evalSection (LanglandsStatement.pointSection p) Z.obj
  let fstR := pathFibreProduct.fst ev e
  have hπ : SSet.leftFibrations (nerveMap π) :=
    (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (CommRingCat.of k)).obj S)).leftFibrations_pointsProjection
  have hr : SSet.leftFibrations (nerveMap r) := leftFibrations_propertyAlgebras hB
  have hS : SSet.leftFibrations (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  have hL : SSet.leftFibrations (localSystems X Z).obj.hom := (localSystems X Z).property
  have := kanComplex_fibre_of_leftFibration hπ (nerveEquiv.symm R)
  have := kanComplex_fibre_of_leftFibration hr (nerveEquiv.symm R)
  have := kanComplex_fibre_of_leftFibration hL (vertex R)
  have := kanComplex_fibre_of_leftFibration Z.property (vertex R)
  have := kanComplex_fibre_of_leftFibration hι.1 (vertex R)
  have := kanComplex_fibre_of_leftFibration
    (pathFibreProduct.leftFibrations_hom ev e hL hS Z.property) (vertex R)
  have : SSet.KanComplex (pullback (Over.mk (nerveMap π)).hom
      (SSet.const (X := Δ[0]) (nerveEquiv.symm R))) :=
    kanComplex_fibre_of_leftFibration hπ (nerveEquiv.symm R)
  have : SSet.KanComplex (pullback (Over.mk (nerveMap r)).hom
      (SSet.const (X := Δ[0]) (nerveEquiv.symm R))) :=
    kanComplex_fibre_of_leftFibration hr (nerveEquiv.symm R)
  have hj := isWeakEquivalence_fibrePushforward_schemePoints hι R
  let j := fibrePushforward (P := Over.mk (nerveMap π)) ι.left (Over.w ι)
    (rfl : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R) = vertex R)
  suffices hkk : HigherCat.IsWeakEquivalence (j ≫ overFibreMap a (vertex R)) from
    hj.of_comp_left hkk
  obtain ⟨hloops, hinj⟩ := loops_and_injective_fibre_rigidified
    (ofAlgebraFunctor_reducedPiZero k) p R e (isEquivalence_toAnimated k) ψ hψ
    (π₀_mk_trivialVertex_eq e hψη he R)
    (fun s s' hs hs' h h' m m' hm hm' hm₀ hm₀' =>
      indexSectionHom_eq p R s s' hs hs' h h' m m' hm hm' (hm₀.trans hm₀'.symm))
    (fun s s' hs hs' h h' m hm => exists_indexSectionHom_id_at_point p R s s' hs hs' h h' m hm)
  -- classes of bundles
  let push := fibrePushforward (P := Over.mk (nerveMap r)) f.left (Over.w f)
    (rfl : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R) = vertex R)
  have hpush : HigherCat.IsWeakEquivalence push :=
    isWeakEquivalence_fibrePushforward_of_familyAt f hfR (nerveEquiv.symm R)
  let cls : r.Fiber R → SSet.π₀ (pullback (nerveMap r)
      (SSet.const (X := Δ[0]) (nerveEquiv.symm R))) := fun A =>
    SSet.π₀.mk ((nerveFiberToPullback r R).app (op ⦋0⦌) (nerveEquiv.symm A))
  let ptS : π.Fiber R → SSet.π₀ (pullback (nerveMap π)
      (SSet.const (X := Δ[0]) (nerveEquiv.symm R))) := fun b =>
    SSet.π₀.mk ((nerveFiberToPullback π R).app (op ⦋0⦌) (nerveEquiv.symm b))
  have hsurj : ∀ {D : Type (u + 1)} [Category.{u} D] (q : D ⥤ CommAlgCat.{u} k)
      (x : SSet.π₀ (pullback (nerveMap q) (SSet.const (X := Δ[0]) (nerveEquiv.symm R)))),
      ∃ b : q.Fiber R,
        SSet.π₀.mk ((nerveFiberToPullback q R).app (op ⦋0⦌) (nerveEquiv.symm b)) = x := by
    intro D _ q x
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    obtain ⟨y, rfl⟩ := ((isIso_iff_bijective ((nerveFiberToPullback q R).app (op ⦋0⦌))).1
      inferInstance).2 x
    exact ⟨nerveEquiv y, congrArg (fun z => SSet.π₀.mk ((nerveFiberToPullback q R).app (op ⦋0⦌) z))
      (nerveEquiv.symm_apply_apply y)⟩
  have key : ∀ b : π.Fiber R,
      SSet.mapπ₀ (overFibreMap fstR (vertex R))
          (SSet.mapπ₀ (j ≫ overFibreMap a (vertex R)) (ptS b)) =
        SSet.mapπ₀ push (cls (Functor.Fiber.mk (a := F.obj b.1) b.2)) := by
    intro b
    refine (mapπ₀_fibrePushforward_lift (P := Over.mk (nerveMap r)) (P' := Over.mk (nerveMap π))
      (w := animatedAlgebras.ofAlgebraFunctor k) rfl (Over.homMk (nerveMap F) rfl) f ι a fstR ha
      (ptS b)).trans (congrArg (SSet.mapπ₀ push) ?_)
    exact (SSet.mapπ₀_mk _ _).trans
      (congrArg SSet.π₀.mk (fibreMap_app_nerveFiberToPullback F rfl b b.2))
  refine HigherCat.isWeakEquivalence_of_bijective_mapπ₀_of_loops _ ⟨?_, ?_⟩ fun z => ?_
  -- points with equivalent values are equal
  · intro x y hxy
    obtain ⟨b, rfl⟩ := hsurj π x
    obtain ⟨b', rfl⟩ := hsurj π y
    have h := hpush.bijective_mapπ₀.1 ((key b).symm.trans
      ((congrArg (SSet.mapπ₀ (overFibreMap fstR (vertex R))) hxy).trans (key b')))
    obtain ⟨m⟩ := exists_fiberHom_of_π₀_eq r R h
    have hm := map_eq_eqToHom_of_fiberHom m
    obtain ⟨⟨Rb, g⟩, rfl⟩ := b
    obtain ⟨⟨Rb', g'⟩, hb'⟩ := b'
    obtain rfl : Rb' = Rb := hb'
    obtain rfl := eq_of_pullbackPoint_hom hterm hσ (g := g) (g' := g') m.1.hom hm
    rfl
  -- every rigidified local system is that of a point
  · intro d
    obtain ⟨x, hx⟩ := hpush.bijective_mapπ₀.2 (SSet.mapπ₀ (overFibreMap fstR (vertex R)) d)
    obtain ⟨A, rfl⟩ := hsurj r x
    have h := (exists_mapπ₀_fibre_rigidified_eq_iff p R e _).1 ⟨d, hx.symm⟩
    obtain ⟨A, rfl⟩ := A
    have hy := areNaturallyEquivalentOver_of_mapπ₀_fibrePushforward_eq
      (P := Over.mk (nerveMap r)) Z.property rfl f ev _ (sectionVertex (r.obj A) e) h
    have hA : AreNaturallyEquivalentOver Z.obj.hom
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A) ≫ (f ≫ ev).left)
        (SSet.const (X := Δ[0]) (e.left.app (op ⦋0⦌) (vertex (r.obj A)))) := by
      have hn : nerveFiberToPullback r (r.obj A) ≫ pullback.fst _ _ =
          nerveMap Functor.Fiber.fiberInclusion := pullback.lift_fst _ _ _
      refine (congrArg₂ (AreNaturallyEquivalentOver Z.obj.hom) ?_ (pullback.lift_fst _ _ _)).mp hy
      refine congrArg (fun z => SSet.const (X := Δ[0]) z ≫ (f ≫ ev).left) ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hn (op ⦋0⦌)) _).trans
        (ComposableArrows.ext₀ rfl)
    obtain ⟨E, hE⟩ := exists_trivialisation_of_value e p hρc hψη hψ he hf A hA
    obtain ⟨-, σ', hσ', -, -⟩ := exists_point_of_morphism p E hE
    obtain ⟨g, n, hn⟩ := exists_pullbackPoint_hom_of_point hterm A.obj hσ'
    let b : π.Fiber (r.obj A) :=
      Functor.Fiber.mk (a := (⟨A.obj.toBunPoint.algebra, g⟩ : SchemePoint S)) rfl
    refine ⟨ptS b, hinj ((key b).trans (Eq.trans (congrArg (SSet.mapπ₀ push) ?_) hx))⟩
    let m : (Functor.Fiber.mk (p := r) (a := F.obj b.1) rfl : r.Fiber (r.obj A)) ⟶
        Functor.Fiber.mk (a := A) rfl :=
      ⟨ObjectProperty.homMk n, IsHomLift.of_fac' _ _ _ rfl rfl
        (hn.trans (by simp; exact ((eqToHom_trans _ _).trans (eqToHom_refl _ _)).symm))⟩
    exact SSet.π₀.sound ((nerve.edgeMk m).map (nerveFiberToPullback r (r.obj A)))
  -- no loops on either side
  · refine HigherCat.IsWeakEquivalence.of_comp_right (hloops (z ≫ j ≫ overFibreMap a _)) ?_
    exact (congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mp
      (isWeakEquivalence_toUnit_loops_schemePoints R z)

end SatakeTheory.RankOne.LanglandsSpectral
