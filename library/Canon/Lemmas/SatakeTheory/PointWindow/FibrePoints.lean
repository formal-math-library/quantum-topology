import Canon.Lemmas.LanglandsTheory.GrassmannianModels.PointModel
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Chains
import Canon.Lemmas.LanglandsTheory.LoopFamilies.SectionImages
import Canon.Lemmas.SatakeTheory.PointFibre.RationalClasses

/-!
# Points of the fibre from loops

Trivial bundles glued off the rational point by a loop over any algebra have a root Zariski locally,
so every class of a loop is Zariski locally that of a point of the fibre at the rational point.

## Main results

* `SatakeTheory.OneLabel.exists_fibrePoint_of_loop`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra
open LanglandsStatement.FactorisationOperation (colour identity)
open LanglandsTheory (exists_runPushMap)
open LanglandsTheory.ChainMoves (Disc IsMove pointMap pointMap_comp pointMap_comp_testHom)
open LanglandsTheory.Grassmannian (gluedChain familyTuple startAround offLabel)
open LanglandsTheory.LoopFamilies (imageHom imageHom_map imageSection imageSection_proj isMove_image
  testHom_constantPoint)
open SatakeTheory.PointFibre
open scoped MonObj TensorProduct

namespace SatakeTheory.OneLabel

/-- Near a prime an invertible module is moved into the multiples of one element. -/
theorem exists_smul_mem_span_of_isPrime {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Invertible R M] (p : Ideal R) [p.IsPrime] :
    ∃ f ∉ p, ∃ m : M, ∀ x : M, f • x ∈ Submodule.span R {m} := by
  obtain ⟨m, φ, hm⟩ : ∃ (m : M) (φ : Module.Dual R M), φ m ∉ p := by
    by_contra! h
    obtain ⟨z, hz⟩ := (Module.Invertible.bijective (R := R) (M := M)).2 1
    refine (Ideal.ne_top_iff_one p).1 ‹p.IsPrime›.ne_top (hz ▸ ?_)
    clear hz
    induction z with
    | zero => rw [map_zero]; exact zero_mem p
    | tmul φ m => exact h m φ
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  refine ⟨φ m, hm, m, fun x => Submodule.mem_span_singleton.2 ⟨φ x, ?_⟩⟩
  have := congrArg (fun t => TensorProduct.lid R M (TensorProduct.map φ LinearMap.id t))
    (Module.Invertible.tmul_comm (R := R) (m₁ := x) (m₂ := m))
  simpa using this

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FinitePresentation k H]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)

include hH

omit [Algebra.FinitePresentation k H] in
/-- **Relative determinants are free Zariski locally.** -/
theorem exists_free_runDet (C : ChainPoint.{u, u + 1} X (hopfGroup k H))
    (p : PrimeSpectrum C.algebra) : ∃ f ∉ p.asIdeal, ∀ (D : ChainPoint.{u, u + 1} X (hopfGroup k H))
      (F : ChainPoint.Hom C D), IsUnit (F.map.hom f) → ∀ E : RootSet D.operation,
        Nonempty (D.RunDet E ≃ₗ[D.algebra] D.algebra) := by
  classical
  choose f hf m hm using fun E : RootSet C.operation =>
    have := LanglandsSpectral.invertible_runDet_chainPoint hH C E
    exists_smul_mem_span_of_isPrime (M := C.RunDet E) p.asIdeal
  have : Finite (RootSet C.operation) :=
    Finite.of_injective RootSet.carrier fun D D' h => RootSet.ext h
  have := Fintype.ofFinite (RootSet C.operation)
  refine ⟨∏ E, f E, fun h => ?_, fun D F hF E => ?_⟩
  · obtain ⟨E, -, hE⟩ := p.isPrime.prod_mem_iff.1 h
    exact hf E hE
  · obtain ⟨q, hspan, -⟩ := exists_runPushMap hH F (RootSet.isComap_comap F.operation E)
    have hu : IsUnit (F.map.hom.toRingHom (f (RootSet.comap F.operation E))) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem f (Finset.mem_univ _))) hF
    have := LanglandsSpectral.invertible_runDet_chainPoint hH D E
    exact ⟨(LinearEquiv.ofBijective _ (Module.Invertible.bijective_of_surjective
      (LanglandsTheory.GrassmannianModels.surjective_toSpanSingleton q hspan hu (hm _)))).symm⟩

include ht in
/-- A chain with free relative determinants under a chain of one step at the point with a move is
that of a point of the fibre with the image of the class of the move. -/
theorem exists_fibrePoint_of_hom {C C' : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (F : ChainPoint.Hom C C') (hC' : C'.operation = identity (FactorisationColour.whole 0 true))
    (e : C.operation = C'.operation) (he : F.operation = eqToHom e)
    (hfree : ∀ E : RootSet C'.operation, Nonempty (C'.RunDet E ≃ₗ[C'.algebra] C'.algebra))
    (hCh : (colour C.operation).isHecke = true)
    (hx : ∀ i, C.points i = constantPoint (ratPoint x) C.algebra)
    [U : Unique {q // q ∈ (C.discOn Set.univ).points}]
    (hU : pointTuple (C.discOn Set.univ) default = constantPoint (ratPoint x) C.algebra)
    (hP : (C.discOn Set.univ).punctured = ∅)
    {h₀ : (ChainPoint.startNode hCh).around Set.univ ≤ (ChainPoint.endNode hCh).offPoints Set.univ}
    {s₀ : Disc C ((ChainPoint.startNode hCh).around Set.univ) ⟶
      (C.torsor ((ChainPoint.startNode hCh).around Set.univ)).tot}
    {hs₀ : s₀ ≫ (C.torsor _).proj = 𝟙 _}
    {s : Disc C ((ChainPoint.endNode hCh).around Set.univ) ⟶
      (C.torsor ((ChainPoint.endNode hCh).around Set.univ)).tot}
    {hs : s ≫ (C.torsor _).proj = 𝟙 _}
    {b : Disc C ((ChainPoint.endNode hCh).offPoints Set.univ) ⟶ hopfGroup k H}
    (hb : IsMove h₀ ((ChainPoint.endNode hCh).around_le_offPoints Set.univ) hs₀ hs b) :
    ∃ (a : (grassmannianGerbeAt (H := H) x).obj) (φ : C'.algebra ⟶ a.obj.obj.point.chain.algebra),
      IsIso φ ∧ pointClass a.obj.obj ht a.property =
        (torsorGrassmannian (hopfGroup k H)).map (F.map ≫ φ) (loopTorsorClass k H C.algebra
          (pointMap (puncturedFunctionsEquiv (D := C.discOn Set.univ) ht hU hP).toAlgHom b)) := by
  have hCh' : (colour C'.operation).isHecke = true := by rw [hC']; rfl
  obtain ⟨e₀, e₁, e₂⟩ := LanglandsTheory.lift_nodes_of_eqToHom (f := F.operation) e he hCh hCh'
  obtain ⟨R, rfl⟩ : ∃ R : RootedChainPoint.{u, u + 1} k H X, R.chain = C' :=
    ⟨LanglandsTheory.UnitSection.freeRooted C' (fun E => (hfree E).some.toLinearMap)
      (fun E => (hfree E).some.bijective) fun _ _ _ =>
        LanglandsTheory.Grassmannian.not_isSplit_identity hC', rfl⟩
  let σ := imageSection F (m := (ChainPoint.startNode hCh').around Set.univ) e₀.ge s₀ hs₀
  let A : RootedGrassmannianPoint k H X 0 :=
    ⟨R, hC', σ, imageSection_proj F⟩
  have hA : ∀ i, A.point.chain.points i =
      testHom (CommAlgCat.ofHom (Algebra.ofId k A.point.chain.algebra)) ≫ x := fun i => by
    rw [testHom_ofId_comp]
    exact (F.points_eq i).trans ((congrArg (testHom F.map ≫ ·) (hx _)).trans
      (testHom_constantPoint _ _))
  refine ⟨⟨⟨A, LanglandsTheory.Grassmannian.hasBaseChanges_point hH A⟩, hA⟩, 𝟙 _, inferInstance, ?_⟩
  refine (pointClass_eq_loopTorsorClass (A := A) ht hA
    (isMove_image F e₀.ge e₁.ge e₂.ge hb)).trans ?_
  refine Eq.trans ?_ (AlgebraicGeometry.map_loopTorsorClass k H (F.map ≫ 𝟙 _) _).symm
  refine congrArg (loopTorsorClass k H R.chain.algebra) ?_
  let := uniquePoint A hA
  have hn := LanglandsTheory.LoopFamilies.puncturedFunctionsEquiv_naturality
    (D := C.discOn Set.univ) (E := R.chain.discOn Set.univ) ht hU hP rfl
    (discOn_punctured (A := A) _) (imageHom F e₁.ge) (imageHom F e₂.ge) rfl
  refine (pointMap_comp_testHom _ _ _).trans ((congrArg (pointMap · b) ?_).trans
    (pointMap_comp (LaurentSeries.mapCoeffAlgHom (F.map ≫ 𝟙 _).hom) _ _))
  refine hn.trans ?_
  rw [imageHom_map, Category.comp_id]


include ht in
/-- **The class of a loop is Zariski locally that of a point of the fibre.** -/
theorem exists_fibrePoint_of_loop {R : CommAlgCat.{u} k} (g : LoopGroup k H R)
    (p : PrimeSpectrum R) :
    ∃ (a : (grassmannianGerbeAt (H := H) x).obj) (φ : R ⟶ a.obj.obj.point.chain.algebra),
      φ.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap φ.hom.toRingHom) ∧
      pointClass a.obj.obj ht a.property =
        (torsorGrassmannian (hopfGroup k H)).map φ (loopTorsorClass k H R g) := by
  let y := constantPoint (ratPoint x) R
  let D : PuncturedDiscData X := startAround.disc (familyTuple y)
  let U : Unique {q // q ∈ D.points} :=
    { default := ⟨y, (ChainNode.mem_pointsAt _).2 ⟨(0 : Fin 1), trivial, rfl⟩⟩
      uniq := fun ⟨q, hq⟩ => Subtype.ext (by
        obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
        rfl) }
  have hP : D.punctured = ∅ :=
    Finset.eq_empty_of_forall_notMem fun _ hq =>
      let ⟨_, hi, _⟩ := (ChainNode.mem_pointsAt _).1 hq
      hi.elim
  let ψ := puncturedFunctionsEquiv (D := D) ht rfl hP
  let b : testScheme (PuncturedDiscData.functionsFunctor.obj (offLabel.disc (familyTuple y))) ⟶
      hopfGroup k H := (LanglandsTheory.testPointsEquiv (H := H) ψ).symm g
  obtain ⟨f, hf, hfree⟩ : ∃ f : R, f ∉ p.asIdeal ∧ ∀ (D : ChainPoint.{u, u + 1} X (hopfGroup k H))
      (F : ChainPoint.Hom (gluedChain (H := H) (x := y) b) D), IsUnit (F.map.hom f) →
        ∀ E : RootSet D.operation, Nonempty (D.RunDet E ≃ₗ[D.algebra] D.algebra) :=
    exists_free_runDet hH (gluedChain (H := H) (x := y) b) p
  let φ : R ⟶ CommAlgCat.of k (Localization.Away f) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f))
  have hφ : IsUnit (φ.hom f) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f
  let F := LanglandsSpectral.ChainPoint.toPush (gluedChain (H := H) (x := y) b) (𝟙 _) φ
  obtain ⟨a, χ, hχ, ha⟩ := exists_fibrePoint_of_hom hH ht F rfl rfl rfl (hfree _ F hφ) rfl
    (fun _ => rfl) (U := U) rfl hP (LanglandsTheory.Grassmannian.isMove_gluedChain b)
  have hbij : Function.Bijective χ.hom.toRingHom := ConcreteCategory.bijective_of_isIso χ
  refine ⟨a, φ ≫ χ, ?_, ?_, ha.trans ?_⟩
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

end SatakeTheory.OneLabel

end
