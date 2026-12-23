import Canon.Lemmas.MainEquivalence.Hecke.ChainClasses
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.WindowValues

/-!
# Chains with one label and a class

A chain of one modification at one point of the curve may have a class at the point: its first
bundle has a section on the disc there, which trivialises the last bundle off the point.  With this
section the chain is a point of the Beilinson–Drinfeld Grassmannian, and its point of the affine
Grassmannian is the class.

## Main results

* `SatakeTheory.MainEquivalence.exists_frame_of_hasDiscClass`: the section and its class.
* `SatakeTheory.MainEquivalence.exists_openPoint_of_hasDiscClass`: the point of the Grassmannian.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SSet LanglandsTheory.Hecke DerivedGeometry
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.ChainPoint (functionsTestHom_comp)
open LanglandsStatement.ChainPoint.Sanity (functionsTestHom_eq_id)
open LanglandsStatement.FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre (puncture allPunctured lastNode offFrame modification)
open SatakeTheory.OpenWindow SatakeTheory.LocalHecke

namespace SatakeTheory.MainEquivalence

section Frame

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {A : RootedGrassmannianPoint k H X 0}
  {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  {d₀ d₁ : A.point.chain.discOn Set.univ ⟶ pointDisc x}
  {d' : allPunctured (A.point.chain.discOn Set.univ) ⟶ allPunctured (pointDisc x)}

/-- The discs of a chain and of its point, with and without the point. -/
theorem discHom_comp_puncture (h₁ : d₁.map = d'.map) :
    functionsTestHom X d' ≫ functionsTestHom X (ChainNode.discHom A.point.chain.disjoint
      ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ)) =
        functionsTestHom X (puncture (pointDisc x)) ≫ functionsTestHom X d₁ :=
  (functionsTestHom_comp (ChainNode.discHom A.point.chain.disjoint
    ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ)) d' (d₁ ≫ puncture (pointDisc x))
    ((Category.id_comp d'.map).trans (h₁.symm.trans (Category.comp_id d₁.map).symm))).trans
      (functionsTestHom_comp d₁ (puncture (pointDisc x)) _ rfl).symm

/-- **The class of a chain whose first bundle is trivialised** is that of its modification. -/
theorem toClass_eq_pullback_modification (h₀ : d₀.map = d'.map) (h₁ : d₁.map = d'.map)
    {t : testScheme (functionsFunctor.obj (allPunctured (pointDisc x))) ⟶
      (A.point.chain.torsor (topNode A.isHecke)).tot}
    (ht : t ≫ (A.point.chain.torsor (topNode A.isHecke)).proj = functionsTestHom X d')
    (ht₀ : t ≫ (A.point.chain.restrict
      (le_topNode A.isHecke (ChainPoint.startNode A.isHecke) ∅)).hom =
        functionsTestHom X (puncture (pointDisc x)) ≫ functionsTestHom X d₀ ≫ A.frame)
    {a : TrivialisedTorsor (hopfGroup k H) (functionsTestHom X (puncture (pointDisc x)))}
    (m : MapOver (functionsTestHom X d₁) a.torsor (A.point.chain.torsor (lastNode A)))
    (ht₁ : t ≫ (A.point.chain.restrict
      (le_topNode A.isHecke (ChainPoint.endNode A.isHecke) ∅)).hom = a.triv ≫ m.hom) :
    a.toClass = (modification A).toClass.pullback (functionsTestHom X d₁) (functionsTestHom X d')
      (discHom_comp_puncture h₁) := by
  refine TrivialisedTorsor.toClass_eq_pullback (a := modification A) (b := a) _ m.hom m.isPullback
    m.act_hom ?_
  let r : topNode A.isHecke ≤ PointFibre.offNode A :=
    ⟨subset_rfl, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  have key : t = functionsTestHom X d' ≫ offFrame A ≫ (A.point.chain.restrict r).hom := by
    apply (A.point.chain.restrict
      (le_topNode A.isHecke (ChainPoint.startNode A.isHecke) ∅)).isPullback.hom_ext
    · rw [ht₀, Category.assoc, Category.assoc, A.point.chain.restrict_trans, offFrame]
      refine Eq.trans ?_ (congrArg (functionsTestHom X d' ≫ ·) (IsPullback.lift_fst _ _ _ _).symm)
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ A.frame) (discHom_comp_puncture h₀).symm
    · rw [ht, Category.assoc, Category.assoc, (A.point.chain.restrict r).isPullback.w, offFrame]
      refine Eq.trans ?_ (congrArg (functionsTestHom X d' ≫ ·)
        (IsPullback.lift_snd_assoc _ _ _ _ _).symm)
      rw [Category.id_comp]
      exact (functionsTestHom_comp _ _ _ (Category.id_comp _)).symm
  refine ht₁.symm.trans ((congrArg (· ≫ _) key).trans ?_)
  rw [Category.assoc, Category.assoc, A.point.chain.restrict_trans]
  rfl

end Frame

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The frame of a chain with one label** and a class. -/
theorem exists_frame_of_hasDiscClass {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
    (hs : IsCoordinate X.hom s) {C : RootedChainPoint.{u, u + 1} k H X}
    (hC : C.chain.operation = identity (FactorisationColour.whole 0 true))
    {h : (colour C.chain.operation).isHecke = true} {R : CommAlgCat.{u} k} {φ : C.chain.algebra ⟶ R}
    [IsIso φ] {x : testScheme R ⟶ X} (hx : ⊤ ≤ x.left ⁻¹ᵁ V) {c : PointClass (hopfGroup k H) x}
    (hc : HasDiscClass C.chain h φ c) :
    ∃ (f : _) (hf : _) (hA : IsLabelIn V (⟨C, hC, f, hf⟩ : RootedGrassmannianPoint k H X 0)),
      openClass hV hs hA = (torsorGrassmannian (hopfGroup k H)).map (inv φ)
        (seriesClass hV hs (isDiscIn_pointDisc hx) c) := by
  obtain ⟨d₀, d', d₁, ⟨h₀, h', h₁⟩, f, t, a, m, hf, ht, ht₀, ht₁, rfl⟩ := hc
  -- the disc of the chain is that of the point
  have hp (q) (hq : q ∈ (C.chain.discOn Set.univ).points) : q = testHom (inv φ) ≫ x := by
    have hl : ∀ i j : Label C.chain.operation, i = j := by
      rw [hC]
      exact fun i j => Subsingleton.elim (α := Fin 1) i j
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    obtain ⟨_, hr, hr'⟩ := d₀.exists_eq x (Finset.mem_singleton_self x)
    obtain ⟨j, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hr
    have e : testHom φ ≫ C.chain.points i = x := by
      rw [← hr', ← h₀, hl j i]
    rw [← e, ← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id,
      PuncturedDiscData.testHom_id, Category.id_comp]
  let e₀ : pointDisc x ⟶ C.chain.discOn Set.univ := pointDiscHom (inv φ) hp
  have he : functionsTestHom X e₀ ≫ functionsTestHom X d₀ = 𝟙 _ :=
    (functionsTestHom_comp d₀ e₀ (d₀ ≫ e₀) rfl).trans (functionsTestHom_eq_id _
      ((congrArg (· ≫ inv φ) h₀).trans (IsIso.hom_inv_id φ)))
  have he' : functionsTestHom X d₀ ≫ functionsTestHom X e₀ = 𝟙 _ :=
    (functionsTestHom_comp e₀ d₀ (e₀ ≫ d₀) rfl).trans (functionsTestHom_eq_id _
      ((congrArg (inv φ ≫ ·) h₀).trans (IsIso.inv_hom_id φ)))
  have hf' : f = functionsTestHom X d₀ ≫ functionsTestHom X e₀ ≫ f :=
    (Category.id_comp _).symm.trans ((congrArg (· ≫ f) he'.symm).trans (Category.assoc _ _ _))
  let A : RootedGrassmannianPoint k H X 0 := ⟨C, hC, functionsTestHom X e₀ ≫ f,
    (Category.assoc _ _ _).trans ((congrArg (functionsTestHom X e₀ ≫ ·) hf).trans he)⟩
  have hA : IsLabelIn V A := fun i => by
    rw [show A.point.chain.points i = testHom (inv φ) ≫ x from
      hp _ ((ChainNode.mem_pointsAt _).2 ⟨i, trivial, rfl⟩)]
    exact le_preimage_comp _ hx
  have key : seriesClass hV hs (isDiscIn_pointDisc hx) a.toClass =
      (torsorGrassmannian (hopfGroup k H)).map d₁.map (openClass hV hs hA) :=
    PointFibre.pullback_pullback_eq (modification A).toClass _
      (toClass_eq_pullback_modification (A := A) (d₀ := d₀) (d' := d') (h₀.trans h'.symm)
        (h₁.trans h'.symm) ht (ht₀.trans (congrArg (_ ≫ ·) hf')) m ht₁) (openOff_comp hV hs hA)
      (seriesOff_comp hV hs (isDiscIn_pointDisc hx)) (puncturedDiscOverMap_comp d₁.map)
      (seriesOn_naturality hV hs hA.isDiscIn (isDiscIn_pointDisc hx) d₁)
      (seriesOff_naturality hV hs hA.isDiscIn (isDiscIn_pointDisc hx) d₁ d' (h'.trans h₁.symm))
  have key' : seriesClass hV hs (isDiscIn_pointDisc hx) a.toClass =
      (torsorGrassmannian (hopfGroup k H)).map φ (openClass hV hs hA) := h₁ ▸ key
  exact ⟨_, _, hA, by rw [key', ← Functor.map_comp_apply, IsIso.hom_inv_id, Functor.map_id_apply]⟩

/-- **Chains with one label** and a class are points of the affine Grassmannian. -/
theorem exists_openPoint_of_hasDiscClass [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {V : X.left.Opens}
    {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
    {a : (localFibre hL (identity (heckeColour.{u} 0))).obj}
    (ha : (colour a.1.chain.operation).isHecke = true) {R : CommAlgCat.{u} k}
    {φ : (localFibre hL (identity (heckeColour.{u} 0))).p.obj a ⟶ R} [IsIso φ]
    {x : testScheme R ⟶ X} (hx : ⊤ ≤ x.left ⁻¹ᵁ V) {c : PointClass (hopfGroup k H) x}
    (h : HasDiscClass a.1.chain ha φ c) :
    ∃ (b : (openGrassmannian H V).obj) (m : a ⟶ openPointChain hL b)
      (ψ : R ⟶ (openGrassmannian H V).p.obj b) (_ : IsIso ψ),
        φ ≫ ψ = (localFibre hL (identity (heckeColour.{u} 0))).p.map m ∧
          (movingClass hV hs).cls b = (torsorGrassmannian (hopfGroup k H)).map ψ
            (seriesClass hV hs (isDiscIn_pointDisc hx) c) := by
  let φ' : a.1.chain.algebra ⟶ R := φ
  have : IsIso φ' := inferInstanceAs (IsIso φ)
  obtain ⟨f, hf, hA, e⟩ := exists_frame_of_hasDiscClass hV hs a.2 (φ := φ') hx h
  let b : (openGrassmannian H V).obj :=
    ⟨⟨⟨a.1, a.2, f, hf⟩, LanglandsTheory.Grassmannian.hasBaseChanges_point hH _⟩, hA⟩
  let ψ : R ⟶ a.1.chain.algebra := inv φ'
  have hψ : IsIso ψ := inferInstance
  exact ⟨b, 𝟙 a, ψ, hψ, (IsIso.hom_inv_id φ').trans
    ((localFibre hL (identity (heckeColour.{u} 0))).p.map_id a).symm, e⟩

end SatakeTheory.MainEquivalence

end
