import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.MainEquivalence.Isogeny.FieldClasses
import Canon.Lemmas.SatakeTheory.OpenWindow.LoopPoints
import Canon.Lemmas.SatakeTheory.OpenWindow.MovingChains

/-!
# Moving points of the Grassmannian over algebraically closed fields

Over an algebraically closed field a point of the Beilinson–Drinfeld Grassmannian of one point whose
label lies in an affine open with a coordinate is given by the label and the class of a loop.  So a
point lifts along a homomorphism of groups as soon as its loop does.

## Main results

* `MainEquivalence.exists_loop_openClass`: classes along a homomorphism.
* `MainEquivalence.nonempty_hom_of_openClass_eq`: points with one label and one class.
* `MainEquivalence.exists_openClass_eq`: a point for each label and each loop.
* `MainEquivalence.exists_hom_grassmannianMap`: lifts of points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsTheory.ChainMoves (Disc existsUnique_isMove pointMap)
open SatakeTheory (IsCoordinate)
open SatakeTheory.MainEquivalence (isogenyHom)
open SatakeTheory.OpenWindow
open SatakeTheory.PointFibre hiding discOn_punctured

namespace MainEquivalence

section Classes

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [Algebra.FinitePresentation k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] [Algebra.FinitePresentation k H₂] {φ : H₂ →ₐc[k] H₁}
  (hφ : DetTransfer.{u, u + 1} φ) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
  (hs : IsCoordinate X.hom s)

/-- **Classes along a homomorphism.** A point over an open of the curve whose second bundle has a
section is the class of a loop, and its image is the class of the image. -/
theorem exists_loop_openClass {A : RootedGrassmannianPoint k H₁ X 0} (hA : IsLabelIn V A)
    {t : Disc A.point.chain (lastNode A) ⟶ (A.point.chain.torsor (lastNode A)).tot}
    (ht : t ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _) :
    ∃ g : LoopGroup k H₁ A.point.chain.algebra,
      openClass hV hs hA = loopTorsorClass k H₁ A.point.chain.algebra g ∧
        openClass hV hs (A := (grassmannianPoint hφ X 0).obj A) hA =
          loopTorsorClass k H₂ A.point.chain.algebra (imagePoint φ _ g) := by
  obtain ⟨b, hb, -⟩ := existsUnique_isMove (firstNode_le_offNode A)
    ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame_proj ht
  refine ⟨_, openClass_eq_loopTorsorClass hV hs hA hb, ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : ∀ D : PuncturedDiscData X, IsDiscIn V D →
      (testScheme (PuncturedDiscData.functionsFunctor.obj (allPunctured D)) ⟶ hopfGroup k H₂) →
        (torsorGrassmannian (hopfGroup k H₂)).obj D.algebra,
      ∀ D hD c, F D hD c = loopTorsorClass k H₂ D.algebra
        (pointMap (openLaurent hD hV hs).toAlgHom c) := ⟨_, fun _ _ _ => rfl⟩
  have h := (openClass_eq_loopTorsorClass (A := (grassmannianPoint hφ X 0).obj A) hV hs hA
    ((induced φ A.point.chain).isMove hb)).trans
      (hF (((grassmannianPoint hφ X 0).obj A).point.chain.discOn Set.univ) _ _).symm
  have h' : openClass hV hs (A := (grassmannianPoint hφ X 0).obj A) hA =
    F (A.point.chain.discOn Set.univ) hA.isDiscIn (b ≫ isogenyHom φ) := h
  exact h'.trans ((hF _ _ _).trans
    (congrArg (loopTorsorClass k H₂ A.point.chain.algebra) (pointMap_isogenyHom φ _ b)))

end Classes

section Fields

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s) {K : Type u} [Field K]
  [Algebra k K] [IsAlgClosed K]

/-- **Points with one label and one class are isomorphic** over algebraically closed fields. -/
theorem nonempty_hom_of_openClass_eq (hH : IsReductive k H) {A B : RootedGrassmannianPoint k H X 0}
    (hA : IsLabelIn V A) (hB : IsLabelIn V B) (eA : A.point.chain.algebra ≅ CommAlgCat.of k K)
    (eB : B.point.chain.algebra ≅ CommAlgCat.of k K)
    {u : testScheme (CommAlgCat.of k K) ⟶ X} (hu : ∀ i, A.point.chain.points i = testHom eA.inv ≫ u)
    (hu' : ∀ i, B.point.chain.points i = testHom eB.inv ≫ u)
    (h : (torsorGrassmannian (hopfGroup k H)).map eA.hom (openClass hV hs hA) =
      (torsorGrassmannian (hopfGroup k H)).map eB.hom (openClass hV hs hB)) :
    Nonempty (A ⟶ B) := by
  let ra : K ≃+* A.point.chain.algebra := (CommAlgCat.algEquivOfIso eA.symm).toRingEquiv
  let rb : K ≃+* B.point.chain.algebra := (CommAlgCat.algEquivOfIso eB.symm).toRingEquiv
  obtain ⟨sA, hsA⟩ := exists_lastSection_of_isAlgClosed (A := A) eA
  obtain ⟨sB, hsB⟩ := exists_lastSection_of_isAlgClosed (A := B) eB
  have : IsLocalRing A.point.chain.algebra := ra.isLocalRing
  have : IsLocalRing B.point.chain.algebra := rb.isLocalRing
  have hsq : ∀ c : B.point.chain.algebra, IsUnit c → IsSquare c := fun c _ => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (rb.symm c)
    exact ⟨rb z, by rw [← map_mul, ← hz, RingEquiv.apply_symm_apply]⟩
  have hc : (torsorGrassmannian (hopfGroup k H)).map (eA ≪≫ eB.symm).hom (openClass hV hs hA) =
      openClass hV hs hB := by
    refine (Functor.map_comp_apply _ _ _ _).trans ((congrArg _ h).trans ?_)
    rw [← Functor.map_comp_apply, Iso.symm_hom, Iso.hom_inv_id, Functor.map_id_apply]
  obtain ⟨f, ⟨⟨hfo, hfF⟩, -⟩, -⟩ := existsUnique_isFramed hV hs hA hB hsA hsB (eA ≪≫ eB.symm).hom
    (fun i => (hu' i).trans (by
      rw [hu, ← Category.assoc, ← PuncturedDiscData.testHom_comp]
      simp)) hc
  obtain ⟨φ, -⟩ := LanglandsTheory.Grassmannian.exists_hom_of_chainHom hH hsq f hfo
    (hfF (start_le_lift A.isHecke B.isHecke A.not_precedes f.operation))
  exact ⟨φ⟩

/-- **Every label and every loop** over an algebraically closed field are those of a point. -/
theorem exists_openClass_eq (hH : IsReductive k H) {u : testScheme (CommAlgCat.of k K) ⟶ X}
    (hu : ⊤ ≤ u.left ⁻¹ᵁ V) (g : LoopGroup k H K) :
    ∃ (b : (grassmannianGerbe k H X 0).obj) (hb : IsLabelIn V b.obj)
      (e : b.obj.point.chain.algebra ≅ CommAlgCat.of k K),
      (∀ i, b.obj.point.chain.points i = testHom e.inv ≫ u) ∧
      (torsorGrassmannian (hopfGroup k H)).map e.hom (openClass hV hs hb) =
        loopTorsorClass k H (CommAlgCat.of k K) g := by
  obtain ⟨A, hA, φ, hφ, ⟨p, -⟩, hl, -, hc⟩ := exists_point_of_loop hV hs hH
    (R := CommAlgCat.of k K) hu g (IsLocalRing.closedPoint K)
  have : Nontrivial A.point.chain.algebra := p.nontrivial
  obtain ⟨q, hq⟩ : ∃ q : A.point.chain.algebra ⟶ CommAlgCat.of k K, φ ≫ q = 𝟙 _ :=
    exists_retraction_of_isAlgClosed (Iso.refl _) φ hφ
  obtain ⟨b, m, e, he⟩ : ∃ (b : (grassmannianGerbe k H X 0).obj) (m : A ⟶ b.obj)
      (e : b.obj.point.chain.algebra ≅ CommAlgCat.of k K), m.hom.chain.map ≫ e.hom = q :=
    have ⟨b, m, e, he⟩ := (grassmannianGerbe k H X 0).exists_lift_iso
      ⟨A, LanglandsTheory.Grassmannian.hasBaseChanges_point hH A⟩ q
    ⟨b, m.hom, e.symm, (Iso.comp_inv_eq e).2 he⟩
  have he' : φ ≫ m.hom.chain.map = e.inv := by
    rw [← cancel_mono e.hom, Category.assoc, he, hq, Iso.inv_hom_id]
  have hp (i) : b.obj.point.chain.points i = testHom e.inv ≫ u := by
    refine (m.hom.chain.points_eq i).trans ?_
    rw [hl, ← he', PuncturedDiscData.testHom_comp, Category.assoc]
  have hb : IsLabelIn V b.obj := fun i => by
    rw [hp i]
    exact le_preimage_comp e.inv hu
  refine ⟨b, hb, e, hp, ?_⟩
  rw [openClass_hom hV hs hA hb m, hc]
  refine (Functor.map_comp_apply _ _ _ _).symm.trans
    ((Functor.map_comp_apply _ φ _ _).symm.trans ?_)
  rw [he, hq, Functor.map_id_apply]

end Fields

section Homomorphism

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [Algebra.FinitePresentation k H₁]
  [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [Algebra.FinitePresentation k H₂] [ConnectedSpace (PrimeSpectrum H₂)] {φ : H₂ →ₐc[k] H₁}
  (hφ : DetTransfer.{u, u + 1} φ) (hH₁ : IsReductive k H₁)
  (hH₂ : IsReductive k H₂) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]

include hH₁ in
/-- **Points lift when their loops do**, over algebraically closed fields. -/
theorem exists_hom_grassmannianMap {a : (grassmannianGerbe k H₂ X 0).obj} (ha : IsLabelIn V a.obj)
    (e : a.obj.point.chain.algebra ≅ CommAlgCat.of k K) (g : LoopGroup k H₁ K)
    (hg : (torsorGrassmannian (hopfGroup k H₂)).map e.hom (openClass hV hs ha) =
      loopTorsorClass k H₂ (CommAlgCat.of k K) (imagePoint φ _ g)) :
    ∃ b : (grassmannianGerbe k H₁ X 0).obj, IsField b.obj.point.chain.algebra ∧
      Nonempty (a ⟶ (grassmannianMap hφ 0 hH₂).obj b) := by
  let u : testScheme (CommAlgCat.of k K) ⟶ X := testHom e.hom ≫ ha.isDiscIn.point
  have hu : ⊤ ≤ u.left ⁻¹ᵁ V := le_preimage_comp e.hom ha.isDiscIn.le_preimage_point
  obtain ⟨b, hb, eb, hp, hc⟩ := exists_openClass_eq hV hs hH₁ hu g
  obtain ⟨t, ht⟩ := exists_lastSection_of_isAlgClosed (A := b.obj) eb
  obtain ⟨g', h₁, h₂⟩ := exists_loop_openClass hφ hV hs hb ht
  rw [h₁, SatakeTheory.OneLabel.map_loopTorsorClass] at hc
  obtain ⟨c, rfl⟩ := SatakeTheory.OneLabel.loopTorsorClass_eq_iff.1 hc
  refine ⟨b, (CommAlgCat.algEquivOfIso eb).toMulEquiv.isField (Field.toIsField K), ?_⟩
  have hpa (i) : a.obj.point.chain.points i = testHom e.inv ≫ u := by
    rw [← Category.assoc, ← PuncturedDiscData.testHom_comp, Iso.hom_inv_id,
      PuncturedDiscData.testHom_id, Category.id_comp]
    exact ha.isDiscIn.eq_point ((ChainNode.mem_pointsAt _).2 ⟨i, trivial, rfl⟩)
  have key : loopTorsorClass k H₂ (CommAlgCat.of k K) (imagePoint φ _
      (pointsMap k H₁ (LaurentSeries.mapCoeffAlgHom eb.hom.hom) g' *
        ArcGroup.toLoopGroup k H₁ (CommAlgCat.of k K) c)) =
      (torsorGrassmannian (hopfGroup k H₂)).map eb.hom
        (openClass hV hs (A := (grassmannianPoint hφ X 0).obj b.obj) hb) := by
    rw [h₂, SatakeTheory.OneLabel.map_loopTorsorClass, map_mul, imagePoint_pointsMap]
    exact (congrArg (fun c => loopTorsorClass k H₂ _ (_ * c)) (imagePoint_pointsMap φ _ c)).trans
      (loopTorsorClass_mul k H₂ _ _ (imagePoint φ _ c))
  obtain ⟨m⟩ := nonempty_hom_of_openClass_eq hV hs hH₂ (A := a.obj)
    (B := (grassmannianPoint hφ X 0).obj b.obj) ha hb e eb hpa hp (hg.trans key)
  exact ⟨ObjectProperty.homMk m⟩

end Homomorphism

end MainEquivalence

end
