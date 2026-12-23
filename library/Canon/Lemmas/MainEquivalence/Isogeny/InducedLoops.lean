import Canon.Lemmas.MainEquivalence.Isogeny.GrassmannianMap
import Canon.Lemmas.SatakeTheory.PointFibre.LoopClass
import Canon.MainEquivalence.IsogenyHom

/-!
# Loops of induced bundles

Let a homomorphism of groups take a point with a chain of modifications to one for the second group.
The sections of its bundles give sections of the induced bundles, and the moves between them are the
images of those between the given sections.  So the loop of a point of the affine Grassmannian goes
to a loop of its image.

## Main definitions and results

* `MainEquivalence.imagePoint`: points of a group along a homomorphism.
* `MainEquivalence.InducedBundles.isMove`: moves along a homomorphism.
* `MainEquivalence.exists_loop_grassmannianPoint`: classes in the affine Grassmannian.
-/

noncomputable section

universe u w

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral
open DerivedGeometry (pullbackPoints)
open LanglandsTheory.ChainMoves
open SatakeTheory.MainEquivalence (isogenyHom)
open scoped MonObj

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] (φ : H₂ →ₐc[k] H₁)

section Points

variable {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

variable (R) in
/-- Points of a group along a homomorphism. -/
def imagePoint : Points k H₁ R →* Points k H₂ R :=
  Units.map (pullbackPoints φ R)

/-- Points along a homomorphism change with the algebra. -/
theorem imagePoint_pointsMap (g : R →ₐ[k] S) (p : Points k H₁ R) :
    imagePoint φ S (pointsMap k H₁ g p) = pointsMap k H₂ g (imagePoint φ R p) :=
  Units.ext rfl

/-- Points over schemes along a homomorphism. -/
theorem pointMap_isogenyHom {A : CommAlgCat.{u} k} (ψ : (A : Type u) →ₐ[k] S)
    (c : testScheme A ⟶ hopfGroup k H₁) :
    pointMap ψ (c ≫ isogenyHom φ) = imagePoint φ S (pointMap ψ c) := by
  have h : Spec.mapMulEquiv.symm (c ≫ isogenyHom φ) =
      pullbackPoints φ A (Spec.mapMulEquiv.symm c) := by
    refine (MulEquiv.symm_apply_eq _).2 ?_
    refine Eq.trans ?_ (algHomEquivSpec_comp (algHomEquivSpec.symm c) (φ : H₂ →ₐ[k] H₁)).symm
    exact (congrArg (· ≫ _) (algHomEquivSpec.apply_symm_apply c)).symm
  exact Units.ext (congrArg (fun z => WithConv.toConv (ψ.comp z.ofConv)) h)

end Points

variable {φ} {X : Over (Spec (CommRingCat.of k))}

namespace InducedBundles

variable [IsProper X.hom] {A : ChainPoint.{u, w} X (hopfGroup k H₁)} (T : InducedBundles φ A)
  {n m N : ChainNode A.operation}

/-- Sections along a homomorphism. -/
theorem section_proj {s : Disc A n ⟶ (A.torsor n).tot} (hs : s ≫ (A.torsor n).proj = 𝟙 _) :
    (s ≫ (T.along n).hom) ≫ (T.chain.torsor n).proj = 𝟙 _ :=
  (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (T.along n).hom_proj).trans hs)

/-- Restrictions of sections along a homomorphism. -/
theorem sectionAt_along (h : n ≤ N) {s : Disc A n ⟶ (A.torsor n).tot}
    (hs : s ≫ (A.torsor n).proj = 𝟙 _) :
    sectionAt (C := T.chain) h (s ≫ (T.along n).hom) (T.section_proj hs) =
      sectionAt h s hs ≫ (T.along N).hom := by
  refine (eq_sectionAt (C := T.chain) h _ _ (T.section_proj (sectionAt_proj h s hs)) ?_).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (T.restrict_along h).symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (sectionAt_restrict h s hs)).trans
    (Category.assoc _ _ _))

/-- **Moves along a homomorphism.** -/
theorem isMove {hn : n ≤ N} {hm : m ≤ N} {s : Disc A n ⟶ (A.torsor n).tot}
    {hs : s ≫ (A.torsor n).proj = 𝟙 _} {t : Disc A m ⟶ (A.torsor m).tot}
    {ht : t ≫ (A.torsor m).proj = 𝟙 _} {b : Disc A N ⟶ hopfGroup k H₁}
    (h : IsMove hn hm hs ht b) :
    IsMove (C := T.chain) hn hm (T.section_proj hs) (T.section_proj ht) (b ≫ isogenyHom φ) := by
  rw [IsMove, T.sectionAt_along hn hs, T.sectionAt_along hm ht]
  refine Eq.trans ?_ (congrArg (· ≫ (T.along N).hom) h)
  rw [Category.assoc, (T.along N).act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]

end InducedBundles

section Classes

open SatakeTheory.PointFibre

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Algebra.FiniteType k H₁]
  [Algebra.FiniteType k H₂] [Algebra.FinitePresentation k H₁] [Algebra.FinitePresentation k H₂]
  (hφ : DetTransfer.{u, u + 1} φ) {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)

/-- **Classes along a homomorphism.** A point of the Grassmannian at a rational point whose second
bundle has a section is the class of a loop, and its image is the class of the image. -/
theorem exists_loop_grassmannianPoint {A : RootedGrassmannianPoint k H₁ X 0}
    (hA : ∀ i, A.point.chain.points i =
      testHom (CommAlgCat.ofHom (Algebra.ofId k A.point.chain.algebra)) ≫ x)
    {s : Disc A.point.chain (lastNode A) ⟶ (A.point.chain.torsor (lastNode A)).tot}
    (hs : s ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _) :
    ∃ g : LoopGroup k H₁ A.point.chain.algebra,
      pointClass A ht hA = loopTorsorClass k H₁ A.point.chain.algebra g ∧
        pointClass ((grassmannianPoint hφ X 0).obj A) ht hA =
          loopTorsorClass k H₂ A.point.chain.algebra (imagePoint φ _ g) := by
  obtain ⟨b, hb, -⟩ := existsUnique_isMove (firstNode_le_offNode A)
    ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame_proj hs
  refine ⟨_, pointClass_eq_loopTorsorClass ht hA hb, ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : ∀ (D : PuncturedDiscData X) (_ : Unique {q // q ∈ D.points}),
      pointTuple D default = constantPoint (ratPoint x) D.algebra → D.punctured = ∅ →
        (testScheme (PuncturedDiscData.functionsFunctor.obj (allPunctured D)) ⟶ hopfGroup k H₂) →
          (torsorGrassmannian (hopfGroup k H₂)).obj D.algebra,
      ∀ D U hU hP c, F D U hU hP c = loopTorsorClass k H₂ D.algebra
        (pointMap (@puncturedFunctionsEquiv _ _ _ _ _ D U _ _ ht hU hP).toAlgHom c) :=
    ⟨_, fun _ _ _ _ _ => rfl⟩
  have hP := SatakeTheory.PointFibre.discOn_punctured (A := A) Set.univ
  have h := (pointClass_eq_loopTorsorClass (A := (grassmannianPoint hφ X 0).obj A) ht hA
    ((induced φ A.point.chain).isMove hb)).trans
      (hF (((grassmannianPoint hφ X 0).obj A).point.chain.discOn Set.univ) _ rfl hP _).symm
  have h' : pointClass ((grassmannianPoint hφ X 0).obj A) ht hA =
    F (A.point.chain.discOn Set.univ) (uniquePoint A hA) rfl hP (b ≫ isogenyHom φ) := h
  exact h'.trans ((hF _ _ _ _ _).trans
    (congrArg (loopTorsorClass k H₂ A.point.chain.algebra) (pointMap_isogenyHom φ _ b)))

end Classes

end MainEquivalence

end
