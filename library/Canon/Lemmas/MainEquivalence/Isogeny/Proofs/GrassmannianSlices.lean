import Canon.Lemmas.MainEquivalence.Isogeny.InducedRoots
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.FramedChains
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TupleClasses
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.ClosedImages
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.ClosedLifts

/-!
# The Grassmannian of an isogeny is closed

An isogeny of reductive groups maps the Beilinson–Drinfeld Grassmannian with square roots of the
first group to that of the second one.  Chains with a frame at a tuple are classified by
ind-projective functors, and those of the first group are the ones of which the induced chain is the
given one.  So the slices of the map at reduced points are closed in these functors.

## Main definitions

* `MainEquivalence.TupleChain.along`: chains with a frame along a map of groups.
* `MainEquivalence.TupleChain.ofPoint`: the chain of a point of the Grassmannian.

## Main results

* `MainEquivalence.exists_ofPoint_eq`
* `MainEquivalence.hasClosedSlice_grassmannianMap`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.LocalHecke
open LanglandsStatement.FactorisationOperation (Label colour identity)

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}

namespace TupleChain

section

variable [IsSmoothProjectiveCurve X.hom] [Algebra.FiniteType k H₂]
  {ρ : FactorisationOperation.{u + 1}} {hρ : IsParallel ρ} {R : CommAlgCat.{u} k}
  {y : Label ρ → (testScheme R ⟶ X)} {A B : TupleChain H₁ hρ y}

variable (φ) in
/-- The chain induced along a map of groups. -/
def along (A : TupleChain H₁ hρ y) : TupleChain H₂ hρ y where
  chain := (induced φ A.chain).chain
  operation_eq := A.operation_eq
  frame := (induced φ A.chain).firstFrame A.frame
  map := A.map
  points_eq := A.points_eq

/-- The maps of induced chains. -/
def Hom.along (f : A.Hom B) : (A.along φ).Hom (B.along φ) where
  hom := InducedBundles.map _ _ f.hom
  operation_eq := f.operation_eq
  frame_eq := (InducedBundles.pushFirstFrame_firstFrame _ _ f.hom A.isParallel
    B.isParallel.isHecke A.frame).trans (congrArg _ f.frame_eq)
  map_eq := f.map_eq

end

section

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [IsProper X.hom]
  {n : ℕ} {R : CommAlgCat.{u} k} {y : Label (identity (heckeColour.{u} n)) → (testScheme R ⟶ X)}

/-- The chain of a point of the Grassmannian with its trivialisation. -/
def ofPoint (A : RootedGrassmannianPoint k H X n) (m : R ⟶ A.point.chain.algebra)
    (hm : ∀ j, A.point.chain.points (labelsAt A.operation_eq j) = testHom m ≫ y j) :
    TupleChain H (isParallel_identity n) y :=
  ⟨A.point.chain, A.operation_eq, ⟨A.frame, A.frame_proj⟩, m, hm⟩

/-- The maps of these chains. -/
def homOfPoint {A B : RootedGrassmannianPoint k H X n} (g : A ⟶ B) {m : R ⟶ A.point.chain.algebra}
    {m' : R ⟶ B.point.chain.algebra} {hm hm'} (h : m ≫ g.hom.chain.map = m') :
    (ofPoint (y := y) A m hm).Hom (ofPoint B m' hm') :=
  ⟨g.hom.chain, g.operation_eq, pullSection_eq_iff.2 g.frame_eq, h⟩

omit [Algebra.FiniteType k H] in
/-- The points of a chain below another one. -/
theorem points_eq_of_hom {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
    {ρ : FactorisationOperation.{u + 1}} (hA : A.operation = ρ) (hB : B.operation = ρ)
    (hg : g.operation = eqToHom (hA.trans hB.symm)) (j : Label ρ) :
    B.points (labelsAt hB j) = testHom g.map ≫ A.points (labelsAt hA j) := by
  rw [g.points_eq, (identityMap_facts hA hB hg).2.2.1 j]

end

end TupleChain

variable [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  (hφ : DetTransfer.{u, u + 1} φ) {n : ℕ} [IsAlgClosed k] [CharZero k]
  [ConnectedSpace (PrimeSpectrum H₂)] [IsSmoothProjectiveCurve X.hom]

open TupleChain

/-- **Chains below a point of the Grassmannian** come from points of the Grassmannian. -/
theorem exists_ofPoint_eq (hH₂ : IsReductive k H₂) {v : RootedGrassmannianPoint k H₂ X n}
    {y : Label (identity (heckeColour.{u} n)) → (testScheme v.point.chain.algebra ⟶ X)} {hv}
    {Q : TupleChain H₁ (isParallel_identity n) y} (f : (ofPoint v (𝟙 _) hv).Hom (Q.along φ)) :
    ∃ (w : RootedGrassmannianPoint k H₁ X n) (g : v ⟶ (grassmannianPoint hφ X n).obj w)
      (hw : _), ofPoint w g.hom.chain.map hw = Q := by
  obtain ⟨B, l, e, hl⟩ := exists_rootedChainPoint_over (invertible_runDet_chainPoint hH₂)
    (fun {_ _} f {_ _} h => exists_runPushMap hH₂ f h)
    (fun P {_ _ _} h => (RunMul.exists_bijective_runCompositeMap hH₂ P h).imp fun _ h => h.2)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH₂ f h₁ h₂ h₃ h h') v.point f.hom
  obtain ⟨c, ho, s, p, hp⟩ := Q
  obtain ⟨C, rfl, rfl⟩ := exists_rootedFunctor_obj_eq hφ e
  have hl' : RootedChainPoint.Hom.chain l = f.hom := (ChainPoint.Hom.comp_id _).symm.trans hl
  obtain rfl : (RootedChainPoint.Hom.chain l).map = p :=
    (congrArg ChainPoint.Hom.map hl').trans ((Category.id_comp _).symm.trans f.map_eq)
  exact ⟨⟨C, ho, s.1, s.2⟩, ⟨l, (congrArg ChainPoint.Hom.operation hl').trans f.operation_eq,
    pullSection_eq_iff.1 ((congrFun (pushFirstFrame_congr hl' _ _) _).trans f.frame_eq)⟩, hp, rfl⟩

/-- **The Grassmannian along an isogeny is closed** at reduced points. -/
theorem hasClosedSlice_grassmannianMap [ConnectedSpace (PrimeSpectrum H₁)] (hH₁ : IsReductive k H₁)
    (hH₂ : IsReductive k H₂) (v : (grassmannianGerbe k H₂ X n).obj)
    (hv : Algebra.FiniteType k v.obj.point.chain.algebra)
    (hv' : IsReduced v.obj.point.chain.algebra) : HasClosedSlice (grassmannianMap hφ n hH₂) v := by
  let J := grassmannianMap hφ (X := X) n hH₂
  let y (j : Label (identity (heckeColour.{u} n))) :
      testScheme v.obj.point.chain.algebra ⟶ X :=
    v.obj.point.chain.points (labelsAt v.obj.operation_eq j)
  have hy : IsClusterDisjoint X (colour (identity (heckeColour.{u} n))) y := by
    have key {τ σ : FactorisationOperation.{u + 1}} (e : τ = σ)
        (x : Label τ → (testScheme v.obj.point.chain.algebra ⟶ X))
        (hx : IsClusterDisjoint X (colour τ) x) :
        IsClusterDisjoint X (colour σ) fun j => x (labelsAt e j) := by
      subst e
      exact hx
    exact key v.obj.operation_eq _ v.obj.point.chain.disjoint
  obtain ⟨F₁, p₁, c₁, hp₁, hcp₁, hc₁, hs₁⟩ := exists_tupleClasses (isParallel_identity n) hH₁ hy
  obtain ⟨F₂, p₂, c₂, hp₂, -, hc₂, -⟩ := exists_tupleClasses (isParallel_identity n) hH₂ hy
  let V : TupleChain H₂ (isParallel_identity n) y := ofPoint v.obj (𝟙 _) fun j =>
    ((congrArg (· ≫ y j) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp _)).symm
  let T (w : (sliceTotal J v).obj) : TupleChain H₁ (isParallel_identity n) y :=
    ofPoint w.1.obj w.2.hom.hom.chain.map (points_eq_of_hom w.2.hom.hom.chain v.obj.operation_eq
      w.1.obj.operation_eq w.2.hom.operation_eq)
  have hT (w : (sliceTotal J v).obj) : F₂.map (T w).map (c₂ V) = c₂ ((T w).along φ) :=
    (hc₂ _).2 ⟨homOfPoint w.2.hom (Category.id_comp _), rfl⟩
  refine ⟨F₁, p₁, fun w => c₁ (T w), hp₁, fun {w w'} f => ?_, fun w => ?_, fun A hA a => ?_⟩
  · exact (hc₁ _).2 ⟨homOfPoint f.1.hom (congrArg (fun m => m.hom.hom.chain.map) f.2), rfl⟩
  · exact (hcp₁ (T w)).trans (Category.comp_id _).symm
  · obtain ⟨P, rfl, rfl⟩ := hs₁ A a
    obtain ⟨t, ht⟩ := exists_finset_map_eq_iff hv hv' hp₂ hA (F₂.map P.map (c₂ V)) (c₂ (P.along φ))
    refine ⟨t, fun B g _ => Iff.trans ?_ (ht B g)⟩
    obtain ⟨Q, rfl, hQ⟩ := hs₁ B (F₁.map g (c₁ P))
    have hQ' : F₁.map g (c₁ P) = c₁ Q := hQ.symm.trans (Functor.map_id_apply F₁ _ _)
    obtain ⟨f, rfl⟩ := (hc₁ g).1 hQ'
    have h₁ : F₂.map f.hom.map (c₂ (P.along φ)) = c₂ (Q.along φ) := (hc₂ _).2 ⟨f.along, rfl⟩
    have h₂ : F₂.map f.hom.map (F₂.map P.map (c₂ V)) = F₂.map Q.map (c₂ V) :=
      (Functor.map_comp_apply F₂ _ _ _).symm.trans
        (congrArg (fun m => F₂.map m (c₂ V)) f.map_eq)
    have h₃ : F₁.map f.hom.map (F₁.map (eqToHom rfl) (c₁ P)) = c₁ Q :=
      (congrArg (F₁.map f.hom.map) (Functor.map_id_apply F₁ _ _)).trans hQ'
    refine ⟨fun ⟨w, m, hm⟩ => h₂.trans (Eq.trans ?_ h₁.symm), fun h => ?_⟩
    · obtain ⟨g, rfl⟩ := (hc₁ (A := T w) m).1 (hm.trans h₃)
      refine (congrArg (fun m => F₂.map m (c₂ V)) g.map_eq).symm.trans
        ((Functor.map_comp_apply F₂ _ _ _).trans ((congrArg _ (hT w)).trans ?_))
      exact (hc₂ _).2 ⟨g.along, rfl⟩
    · obtain ⟨g, -⟩ := (hc₂ (A := V) (B := Q.along φ) Q.map).1 (h₂.symm.trans (h.trans h₁))
      obtain ⟨w, γ, hw, rfl⟩ := exists_ofPoint_eq hφ hH₂ g
      exact ⟨⟨⟨w, Grassmannian.hasBaseChanges_point hH₁ _⟩, ObjectProperty.homMk γ⟩, 𝟙 _,
        (Functor.map_id_apply F₁ _ _).trans h₃.symm⟩

end MainEquivalence

end
