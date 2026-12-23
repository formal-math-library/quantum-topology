import Canon.Lemmas.SatakeTheory.OpenWindow.MovingClass
import Canon.Lemmas.SatakeTheory.PointWindow.FibrePoints

/-!
# Points of the Grassmannian over an open of the curve from loops

Trivial bundles glued off a moving point of an affine open with a coordinate by a loop over any
algebra have a root Zariski locally.  So each pair of a point of the open and the class of a loop
is Zariski locally that of a point of the Grassmannian.

## Main results

* `SatakeTheory.OpenWindow.exists_point_of_loop`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra
open LanglandsStatement.FactorisationOperation (colour identity)
open LanglandsTheory.ChainMoves (Disc IsMove pointMap pointMap_comp pointMap_comp_testHom)
open LanglandsTheory.Grassmannian (gluedChain familyTuple startAround offLabel)
open LanglandsTheory.LoopFamilies (imageHom imageHom_map imageSection imageSection_proj isMove_image)
open SatakeTheory.PointFibre
open scoped MonObj TensorProduct

namespace SatakeTheory.OpenWindow

/-- The points of an algebra over an open go to such points. -/
theorem le_preimage_comp {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {V : X.left.Opens} {R S : CommAlgCat.{u} k} (φ : R ⟶ S) {u : testScheme R ⟶ X}
    (hu : ⊤ ≤ u.left ⁻¹ᵁ V) : ⊤ ≤ (testHom φ ≫ u).left ⁻¹ᵁ V := fun _ _ => hu trivial

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)

/-- A chain with free relative determinants under a chain of one step over the open with a move is
that of a point of the Grassmannian with the image of the class of the move. -/
theorem exists_point_of_hom {C C' : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (F : ChainPoint.Hom C C') (hC' : C'.operation = identity (FactorisationColour.whole 0 true))
    (e : C.operation = C'.operation) (he : F.operation = eqToHom e)
    (hfree : ∀ E : RootSet C'.operation, Nonempty (C'.RunDet E ≃ₗ[C'.algebra] C'.algebra))
    (hCh : (colour C.operation).isHecke = true) (hD : IsDiscIn V (C.discOn Set.univ))
    {u : testScheme C.algebra ⟶ X} (hu : ⊤ ≤ u.left ⁻¹ᵁ V) (hl : ∀ i, C.points i = u)
    {h₀ : (ChainPoint.startNode hCh).around Set.univ ≤ (ChainPoint.endNode hCh).offPoints Set.univ}
    {s₀ : Disc C ((ChainPoint.startNode hCh).around Set.univ) ⟶
      (C.torsor ((ChainPoint.startNode hCh).around Set.univ)).tot}
    {hs₀ : s₀ ≫ (C.torsor _).proj = 𝟙 _}
    {t : Disc C ((ChainPoint.endNode hCh).around Set.univ) ⟶
      (C.torsor ((ChainPoint.endNode hCh).around Set.univ)).tot}
    {ht : t ≫ (C.torsor _).proj = 𝟙 _}
    {b : Disc C ((ChainPoint.endNode hCh).offPoints Set.univ) ⟶ hopfGroup k H}
    (hb : IsMove h₀ ((ChainPoint.endNode hCh).around_le_offPoints Set.univ) hs₀ ht b) :
    ∃ (A : RootedGrassmannianPoint k H X 0) (hA : IsLabelIn V A)
      (φ : C'.algebra ⟶ A.point.chain.algebra),
      IsIso φ ∧ (∀ i, A.point.chain.points i = testHom (F.map ≫ φ) ≫ u) ∧
      (∃ t, t ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _) ∧
      openClass hV hs hA = (torsorGrassmannian (hopfGroup k H)).map (F.map ≫ φ)
        (loopTorsorClass k H C.algebra (pointMap (openLaurent hD hV hs).toAlgHom b)) := by
  have hCh' : (colour C'.operation).isHecke = true := by rw [hC']; rfl
  obtain ⟨e₀, e₁, e₂⟩ := LanglandsTheory.lift_nodes_of_eqToHom (f := F.operation) e he hCh hCh'
  obtain ⟨R, rfl⟩ : ∃ R : RootedChainPoint.{u, u + 1} k H X, R.chain = C' :=
    ⟨LanglandsTheory.UnitSection.freeRooted C' (fun E => (hfree E).some.toLinearMap)
      (fun E => (hfree E).some.bijective) fun _ _ _ =>
        LanglandsTheory.Grassmannian.not_isSplit_identity hC', rfl⟩
  let σ := imageSection F (m := (ChainPoint.startNode hCh').around Set.univ) e₀.ge s₀ hs₀
  let A : RootedGrassmannianPoint k H X 0 :=
    ⟨R, hC', σ, imageSection_proj F⟩
  have hp : ∀ i, A.point.chain.points i = testHom F.map ≫ u := fun i =>
    (F.points_eq i).trans (congrArg (testHom F.map ≫ ·) (hl _))
  have hA : IsLabelIn V A := fun i => by
    rw [hp i]
    exact le_preimage_comp F.map hu
  refine ⟨A, hA, 𝟙 _, inferInstance, fun i => (hp i).trans (by rw [Category.comp_id]),
    ⟨imageSection F (m := lastNode A) e₁.ge t ht, imageSection_proj F⟩, ?_⟩
  refine (openClass_eq_loopTorsorClass (A := A) hV hs hA
    (isMove_image F e₀.ge e₁.ge e₂.ge hb)).trans ?_
  refine Eq.trans ?_ (AlgebraicGeometry.map_loopTorsorClass k H (F.map ≫ 𝟙 _) _).symm
  refine congrArg (loopTorsorClass k H R.chain.algebra) ?_
  have hn := openLaurent_comp hD hA.isDiscIn hV hs (imageHom F e₁.ge) (imageHom F e₂.ge) rfl
  refine (pointMap_comp_testHom _ _ _).trans ((congrArg (pointMap · b) ?_).trans
    (pointMap_comp (LaurentSeries.mapCoeffAlgHom (F.map ≫ 𝟙 _).hom) _ _))
  refine hn.trans ?_
  rw [imageHom_map, Category.comp_id, mapAlgHom_eq_mapCoeffAlgHom]

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **A point of the open and the class of a loop are Zariski locally those of a point of the
Grassmannian.** -/
theorem exists_point_of_loop {R : CommAlgCat.{u} k} {u : testScheme R ⟶ X}
    (hu : ⊤ ≤ u.left ⁻¹ᵁ V) (g : LoopGroup k H R) (p : PrimeSpectrum R) :
    ∃ (A : RootedGrassmannianPoint k H X 0) (hA : IsLabelIn V A) (φ : R ⟶ A.point.chain.algebra),
      φ.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap φ.hom.toRingHom) ∧
      (∀ i, A.point.chain.points i = testHom φ ≫ u) ∧
      (∃ t, t ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _) ∧
      openClass hV hs hA =
        (torsorGrassmannian (hopfGroup k H)).map φ (loopTorsorClass k H R g) := by
  let D : PuncturedDiscData X := startAround.disc (familyTuple u)
  have hD : IsDiscIn V D :=
    { punctured := Finset.eq_empty_of_forall_notMem fun _ hq =>
        let ⟨_, hi, _⟩ := (ChainNode.mem_pointsAt _).1 hq
        hi.elim
      card_points := Finset.card_eq_one.2 ⟨u, Finset.ext fun q => by
        rw [ChainNode.mem_pointsAt, Finset.mem_singleton]
        exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨(0 : Fin 1), trivial, h.symm⟩⟩⟩
      le_preimage := fun q hq => by
        obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
        exact hu }
  let ψ := openLaurent hD hV hs
  let b : testScheme (PuncturedDiscData.functionsFunctor.obj (offLabel.disc (familyTuple u))) ⟶
      hopfGroup k H := (LanglandsTheory.testPointsEquiv (H := H) ψ).symm g
  obtain ⟨f, hf, hfree⟩ : ∃ f : R, f ∉ p.asIdeal ∧ ∀ (D : ChainPoint.{u, u + 1} X (hopfGroup k H))
      (F : ChainPoint.Hom (gluedChain (H := H) (x := u) b) D), IsUnit (F.map.hom f) →
        ∀ E : RootSet D.operation, Nonempty (D.RunDet E ≃ₗ[D.algebra] D.algebra) :=
    OneLabel.exists_free_runDet hH (gluedChain (H := H) (x := u) b) p
  let φ : R ⟶ CommAlgCat.of k (Localization.Away f) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f))
  have hφ : IsUnit (φ.hom f) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f
  let F := LanglandsSpectral.ChainPoint.toPush (gluedChain (H := H) (x := u) b) (𝟙 _) φ
  obtain ⟨A, hA, χ, hχ, hl, ht, hc⟩ := exists_point_of_hom hV hs F rfl rfl rfl (hfree _ F hφ) rfl
    hD hu (fun _ => rfl) (LanglandsTheory.Grassmannian.isMove_gluedChain b)
  have hbij : Function.Bijective χ.hom.toRingHom := ConcreteCategory.bijective_of_isIso χ
  refine ⟨A, hA, φ ≫ χ, ?_, ?_, hl, ht, hc.trans ?_⟩
  · exact (RingHom.smooth_algebraMap.2
      (inferInstanceAs (Algebra.Smooth R (Localization.Away f)))).comp (.of_bijective hbij)
  · obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away f))) := by
      rw [PrimeSpectrum.localization_away_comap_range _ f]
      exact hf
    refine ⟨PrimeSpectrum.comap (RingEquiv.ofBijective _ hbij).symm.toRingHom q,
      PrimeSpectrum.ext (Ideal.ext fun r => ?_)⟩
    exact iff_of_eq (congrArg (· ∈ q.asIdeal)
      ((RingEquiv.ofBijective _ hbij).symm_apply_apply (algebraMap R (Localization.Away f) r)))
  · exact congrArg (fun g => (torsorGrassmannian (hopfGroup k H)).map (φ ≫ χ)
      (loopTorsorClass k H R g)) ((LanglandsTheory.ChainMoves.pointMap_toAlgHom ψ b).trans
        (MulEquiv.apply_symm_apply _ g))

end SatakeTheory.OpenWindow

end
