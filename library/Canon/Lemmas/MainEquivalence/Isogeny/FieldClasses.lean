import Canon.Lemmas.LanglandsTheory.ChartDetect.SmoothSectionCover
import Canon.Lemmas.MainEquivalence.Isogeny.InducedLoops
import Canon.Lemmas.SatakeTheory.PointWindow.FibrePoints
import Canon.Lemmas.SatakeTheory.PointWindow.FibreWindow

/-!
# Points of the affine Grassmannian over algebraically closed fields

Over an algebraically closed extension of the ground field the second bundle of a point of the
affine Grassmannian at a rational point has a section, so the point has the class of a loop, and two
points with one class are isomorphic.

## Main results

* `MainEquivalence.exists_lastSection_of_isAlgClosed`: the section.
* `MainEquivalence.exists_fibreClass_eq`, `MainEquivalence.nonempty_hom_of_fibreClass_eq`: the
  classes of loops are those of points, which they determine.
* `MainEquivalence.exists_loop_grassmannianFibreMap`: classes along a homomorphism.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsTheory.ChainMoves (Disc)
open SatakeTheory.OneLabel (fibreClass)
open SatakeTheory.PointFibre hiding discOn_punctured

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]

omit [IsAlgClosed k] [CharZero k] in
/-- A smooth covering of an algebraically closed field has a point. -/
theorem exists_retraction_of_isAlgClosed {R S : CommAlgCat.{u} k} (e : R ≅ CommAlgCat.of k K)
    (φ : R ⟶ S) (hφ : φ.hom.toRingHom.Smooth) [Nontrivial S] : ∃ q : S ⟶ R, φ ≫ q = 𝟙 R := by
  let _ : Algebra K S := (φ.hom.toRingHom.comp e.inv.hom.toRingHom).toAlgebra
  have : IsScalarTower k K S := .of_algebraMap_eq fun c => ((e.inv ≫ φ).hom.commutes c).symm
  have : Algebra.FiniteType K S := (RingHom.FiniteType.of_finitePresentation
    hφ.finitePresentation).comp (.of_surjective _ (CommAlgCat.algEquivOfIso e).symm.surjective)
  obtain ⟨z⟩ := LanglandsTheory.exists_algHom_of_finiteType (k := K) (B := S)
  refine ⟨CommAlgCat.ofHom (z.restrictScalars k) ≫ e.inv,
    CommAlgCat.hom_ext (AlgHom.ext fun r => ?_)⟩
  have h : φ.hom r = algebraMap K S (e.hom.hom r) :=
    congrArg φ.hom ((CommAlgCat.algEquivOfIso e).symm_apply_apply r).symm
  change e.inv.hom (z (φ.hom r)) = r
  rw [h, z.commutes]
  exact (CommAlgCat.algEquivOfIso e).symm_apply_apply r

/-- The second bundle of a point over an algebraically closed field has a section. -/
theorem exists_lastSection_of_isAlgClosed {A : RootedGrassmannianPoint k H X 0}
    (e : A.point.chain.algebra ≅ CommAlgCat.of k K) :
    ∃ s : Disc A.point.chain (lastNode A) ⟶ (A.point.chain.torsor (lastNode A)).tot,
      s ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _ := by
  obtain ⟨W, ι, hι, hι', h⟩ := LanglandsTheory.exists_section_after_smooth_cover
    (A.point.chain.discOn Set.univ) (SatakeTheory.PointFibre.discOn_punctured _)
    (A.point.chain.torsor (lastNode A))
  have : Nontrivial A.point.chain.algebra := (CommAlgCat.algEquivOfIso e).toEquiv.nontrivial
  obtain ⟨p, -⟩ := hι' (Classical.arbitrary (PrimeSpectrum A.point.chain.algebra))
  have : Nontrivial W := p.nontrivial
  obtain ⟨q, hq⟩ := exists_retraction_of_isAlgClosed e ι hι
  obtain ⟨s, hs⟩ := h _ (𝟙 _) (SatakeTheory.PointFibre.discOn_punctured _) q hq
  refine ⟨s, hs.trans ?_⟩
  rw [CategoryTheory.Functor.map_id]
  exact CategoryTheory.Functor.map_id (algSpec (CommRingCat.of k)) _

variable [ConnectedSpace (PrimeSpectrum H)] [Algebra.FinitePresentation k H]
  {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)

/-- **Points with one class are isomorphic** over algebraically closed fields. -/
theorem nonempty_hom_of_fibreClass_eq (hH : IsReductive k H)
    {a b : (grassmannianGerbeAt (H := H) x).obj}
    (ea : (grassmannianGerbeAt (H := H) x).p.obj a ≅ CommAlgCat.of k K)
    (eb : (grassmannianGerbeAt (H := H) x).p.obj b ≅ CommAlgCat.of k K)
    (h : (torsorGrassmannian (hopfGroup k H)).map ea.hom ((fibreClass ht).cls a) =
      (torsorGrassmannian (hopfGroup k H)).map eb.hom ((fibreClass ht).cls b)) :
    Nonempty (a ⟶ b) := by
  let A : RootedGrassmannianPoint k H X 0 := a.obj.obj
  let B : RootedGrassmannianPoint k H X 0 := b.obj.obj
  let ra : K ≃+* A.point.chain.algebra := (CommAlgCat.algEquivOfIso ea.symm).toRingEquiv
  let rb : K ≃+* B.point.chain.algebra := (CommAlgCat.algEquivOfIso eb.symm).toRingEquiv
  obtain ⟨sA, hsA⟩ := exists_lastSection_of_isAlgClosed (A := A) ea
  obtain ⟨sB, hsB⟩ := exists_lastSection_of_isAlgClosed (A := B) eb
  have : IsLocalRing A.point.chain.algebra := ra.isLocalRing
  have : IsLocalRing B.point.chain.algebra := rb.isLocalRing
  have hsq : ∀ c : B.point.chain.algebra, IsUnit c → IsSquare c := fun c _ => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (rb.symm c)
    exact ⟨rb z, by rw [← map_mul, ← hz, RingEquiv.apply_symm_apply]⟩
  have hc : (torsorGrassmannian (hopfGroup k H)).map (ea ≪≫ eb.symm).hom
      (pointClass A ht a.property) = pointClass B ht b.property := by
    refine (Functor.map_comp_apply _ _ _ _).trans ((congrArg _ h).trans ?_)
    rw [← Functor.map_comp_apply, Iso.symm_hom, Iso.hom_inv_id, Functor.map_id_apply]
    rfl
  obtain ⟨f, hf, hfo, hfF⟩ :=
    exists_chainHom_of_pointClass_eq ht a.property b.property hsA hsB _ hc
  obtain ⟨φ, rfl⟩ := LanglandsTheory.Grassmannian.exists_hom_of_chainHom hH hsq f hfo
    (hfF (start_le_lift A.isHecke B.isHecke A.not_precedes f.operation))
  exact ⟨ObjectProperty.homMk (ObjectProperty.homMk φ)⟩

/-- **Every loop over an algebraically closed field is the class of a point.** -/
theorem exists_fibreClass_eq (hH : IsReductive k H) (g : LoopGroup k H K) :
    ∃ (b : (grassmannianGerbeAt (H := H) x).obj)
      (e : (grassmannianGerbeAt (H := H) x).p.obj b ≅ CommAlgCat.of k K),
      (torsorGrassmannian (hopfGroup k H)).map e.hom ((fibreClass ht).cls b) =
        loopTorsorClass k H (CommAlgCat.of k K) g := by
  let Y := grassmannianGerbeAt (H := H) x
  obtain ⟨a, φ, hφ, ⟨p, -⟩, ha⟩ := SatakeTheory.OneLabel.exists_fibrePoint_of_loop hH ht
    (R := CommAlgCat.of k K) g (IsLocalRing.closedPoint K)
  have : Nontrivial a.obj.obj.point.chain.algebra := p.nontrivial
  obtain ⟨q, hq⟩ : ∃ q : Y.p.obj a ⟶ CommAlgCat.of k K, φ ≫ q = 𝟙 _ :=
    exists_retraction_of_isAlgClosed (Iso.refl _) φ hφ
  obtain ⟨b, m, hm⟩ := Y.exists_lift a q
  let e : Y.p.obj b ≅ CommAlgCat.of k K := eqToIso (IsHomLift.codomain_eq Y.p q m)
  have he : Y.p.map m ≫ e.hom = q := by simp [e, IsHomLift.fac' Y.p q m]
  refine ⟨b, e, ?_⟩
  rw [← (fibreClass ht).map_cls m, ← Functor.map_comp_apply, he]
  refine (congrArg ((torsorGrassmannian (hopfGroup k H)).map q) ha).trans ?_
  refine (Functor.map_comp_apply _ φ q _).symm.trans ?_
  rw [hq, Functor.map_id_apply]

section Homomorphism

variable {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [Algebra.FinitePresentation k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [Algebra.FinitePresentation k H₂] [ConnectedSpace (PrimeSpectrum H₂)] {φ : H₂ →ₐc[k] H₁}
  (hφ : DetTransfer.{u, u + 1} φ) (hH₂ : IsReductive k H₂)

/-- **Classes along a homomorphism**, over algebraically closed fields. -/
theorem exists_loop_grassmannianFibreMap (b : (grassmannianGerbeAt (H := H₁) x).obj)
    (e : (grassmannianGerbeAt (H := H₁) x).p.obj b ≅ CommAlgCat.of k K) :
    ∃ g : LoopGroup k H₁ K,
      (torsorGrassmannian (hopfGroup k H₁)).map e.hom ((fibreClass ht).cls b) =
        loopTorsorClass k H₁ (CommAlgCat.of k K) g ∧
      (torsorGrassmannian (hopfGroup k H₂)).map e.hom
          ((fibreClass ht).cls ((grassmannianFibreMap hφ hH₂ x).obj b)) =
        loopTorsorClass k H₂ (CommAlgCat.of k K) (imagePoint φ _ g) := by
  obtain ⟨s, hs⟩ := exists_lastSection_of_isAlgClosed (A := b.obj.obj) e
  obtain ⟨g, hg, hg'⟩ := exists_loop_grassmannianPoint hφ ht b.property hs
  refine ⟨pointsMap k H₁ (LaurentSeries.mapCoeffAlgHom e.hom.hom) g, ?_, ?_⟩
  · exact (congrArg ((torsorGrassmannian (hopfGroup k H₁)).map e.hom) hg).trans
      (SatakeTheory.OneLabel.map_loopTorsorClass e.hom g)
  · refine (congrArg ((torsorGrassmannian (hopfGroup k H₂)).map e.hom) hg').trans ?_
    refine (SatakeTheory.OneLabel.map_loopTorsorClass e.hom _).trans ?_
    exact congrArg (loopTorsorClass k H₂ (CommAlgCat.of k K))
      (imagePoint_pointsMap φ (LaurentSeries.mapCoeffAlgHom e.hom.hom) g).symm

end Homomorphism

end MainEquivalence

end
