import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.ClosedSheaf

/-!
# The structure sheaf of a finite affine scheme over a smooth one

Let `W` be a smooth affine scheme and `g : W' ⟶ W` a map from an affine scheme, as prestacks with
initial points over ordinary algebras, finite on these algebras. A finitely generated module over a
smooth algebra is perfect, so the pushforward of the structure sheaf of `W'` is perfect.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.3.

## Main results

* `SatakeTheory.MainEquivalence.isPerfect_valueTuple_of_finite`: finitely generated values.
* `SatakeTheory.MainEquivalence.isPerfectObject_of_finite`: the pushforward is perfect.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral SatakeTheory.CoarseFunctor
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

/-- A semilinear bijection over a finite map of rings keeps finite generation. -/
theorem DerivedGeometry.RingModule.finite_of_bijective {k : Type u} [CommRing k]
    {M N : RingModule k} (K : M ⟶ N) (hK : Function.Bijective K.map) (hr : K.ring.hom.Finite)
    (hN : Module.Finite N.ring N.module) : Module.Finite M.ring M.module := by
  let _ : Algebra M.ring N.ring := K.ring.hom.toRingHom.toAlgebra
  let _ : Module M.ring N.module := Module.compHom _ K.ring.hom.toRingHom
  have : IsScalarTower M.ring N.ring N.module := ⟨fun a b m => mul_smul (K.ring.hom a) b m⟩
  have : Module.Finite M.ring N.ring := hr
  have : Module.Finite M.ring N.module := .trans N.ring _
  let f : M.module →ₗ[M.ring] N.module :=
    { toFun := K.map, map_add' := map_add K.map, map_smul' := fun r m => K.map_smul r m }
  exact Module.Finite.equiv (LinearEquiv.ofBijective f hK).symm

/-- Isomorphisms on both sides keep finite maps of rings. -/
theorem SatakeTheory.MainEquivalence.finite_of_equiv {A B C D : Type*} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] (e : A ≃+* B) (e' : C ≃+* D) {f : A →+* C} {g : B →+* D}
    (h : ∀ a, g (e a) = e' (f a)) (hg : g.Finite) : f.Finite := by
  have hf : f = (e'.symm : D →+* C).comp (g.comp e) :=
    RingHom.ext fun a => (e'.symm_apply_eq.2 (h a)).symm
  rw [hf]
  exact .comp (.of_surjective _ e'.symm.surjective) (hg.comp (.of_surjective _ e.surjective))

/-- A map of algebras that is finite on `H₀` is so on its copy in the homology algebra. -/
theorem CommDGAlgCat.finite_homologyZeroMap {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}
    (f : A ⟶ B) (hf : (CommDGAlgCat.zeroHomologyMap f).Finite) :
    (CommDGAlgCat.homologyZeroMap f).Finite := by
  refine SatakeTheory.MainEquivalence.finite_of_equiv (CommDGAlgCat.zeroClassEquiv A).symm
    (CommDGAlgCat.zeroClassEquiv B).symm (fun r => ?_) hf
  obtain ⟨r, rfl⟩ := (CommDGAlgCat.zeroClassEquiv A).surjective r
  rw [← CommDGAlgCat.zeroClassEquiv_zeroHomologyMap, RingEquiv.symm_apply_apply,
    RingEquiv.symm_apply_apply]
  rfl

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

variable {W : Prestack k}

omit [CharZero k] in
/-- A map through which a finite map factors, up to an isomorphism of the targets, is finite. -/
theorem finite_of_comp_eq {A B C D : CommAlgCat.{u} k} {i : A ⟶ B} {f : B ⟶ D} {g : A ⟶ C}
    {j : C ⟶ D} [IsIso j] (h : i ≫ f = g ≫ j) (hg : g.hom.Finite) : f.hom.Finite := by
  have hj : j.hom.Finite := .of_surjective _ (ConcreteCategory.bijective_of_isIso j).2
  refine AlgHom.Finite.of_comp_finite (f := i.hom) ?_
  have := hj.comp hg
  rwa [← CommAlgCat.hom_comp, ← h] at this

omit [CharZero k] in
/-- On `π₀` an edge is finite if, up to an invertible edge, an edge from an initial point to its
end is so. -/
theorem finite_pointMap {x y : DiscretePoint W.proj} (hx : IsStronglyInitial x.pt)
    (e : Edge x.pt y.pt) (he : (DiscretePoint.hom e).hom.Finite)
    {v w : W.points _⦋0⦌} (i : Edge x.pt v) {j : Edge y.pt w} (hj : IsInvertibleEdge j)
    (ε : Edge v w) : (pointMap (animatedAlgebras.piZero k) W.proj ε).hom.Finite := by
  let π := animatedAlgebras.piZero k
  have : IsIso (pointMap π W.proj j) := isIso_homEquiv_of_isInvertibleEdge (hj.map _)
  obtain ⟨d⟩ := hx.nonempty_edge w
  have h : (x.ringIso.inv ≫ pointMap π W.proj i) ≫ pointMap π W.proj ε =
      DiscretePoint.hom e ≫ y.ringIso.inv ≫ pointMap π W.proj j := by
    rw [Category.assoc, DerivedGeometry.pointMap_comp_of_isStronglyInitial π W.proj hx i ε d,
      ← DerivedGeometry.pointMap_comp_of_isStronglyInitial π W.proj hx e j d, DiscretePoint.hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, π]
  exact finite_of_comp_eq h he

/-- An edge of dg points finite on `π₀` of the animated algebras is finite on `H₀`. -/
theorem finite_zeroHomologyMap {v w : (dgPoints W : SSet.{u + 1}) _⦋0⦌} (c : Edge v w)
    {φ : (algebraOf ((dgPoints.algebra W).app _ v)).1 ⟶
      (algebraOf ((dgPoints.algebra W).app _ w)).1}
    (hφ : (dgPoints.algebra W).app _ c.edge = (algebraEdge φ).edge) {ε : Edge v.1.1 w.1.1}
    (hε : ε.edge = c.edge.1.1)
    (hs : (pointMap (animatedAlgebras.piZero k) W.proj ε).hom.Finite) :
    (CommDGAlgCat.zeroHomologyMap φ).Finite := by
  exact finite_of_equiv (dgPoints.piZeroEquiv v).toRingEquiv (dgPoints.piZeroEquiv w).toRingEquiv
    (fun r => dgPoints.pointMap_piZeroEquiv c hφ ε hε r) hs

/-- Over a smooth algebra a sheaf with finitely generated homology in degree zero alone has perfect
value. -/
theorem isPerfect_valueTuple_of_finite {y : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra W).app _ y = algebraVertex R)
    (hd : ∀ n : ℤ, n ≠ 0 → (DGModule.self R.1.obj).HomologyVanishes n)
    (hsm : Algebra.Smooth k R.1.zeroHomology) {F : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hv : ∀ n : ℤ, n ≠ 0 → Subsingleton ((sheafHomologyIn n W).obj
      (HomotopyCategory.mk y, HomotopyCategory.mk F)).module)
    (hfin : Module.Finite ((sheafHomologyIn 0 W).obj
        (HomotopyCategory.mk y, HomotopyCategory.mk F)).ring
      ((sheafHomologyIn 0 W).obj (HomotopyCategory.mk y, HomotopyCategory.mk F)).module) :
    ∀ b, ((valueTuple W F y).obj b).toDGModule.IsPerfect := by
  let M := moduleOf R ((pointValue hR).app _ F)
  have hM : valueTuple W F y = oneTuple R M := valueTuple_eq_pointValue hR F
  have e : ∀ n : ℤ, (sheafHomologyIn n W).obj (HomotopyCategory.mk y, HomotopyCategory.mk F) =
      (⟨R, M⟩ : SemifreePair k).ringHomologyIn n := fun n =>
    congrArg (fun P : SemifreePair k => P.ringHomologyIn n) (ofVertex_qcohSingle hR F)
  have hv' : ∀ n : ℤ, n ≠ 0 → Subsingleton (M.toDGModule.homology n) := fun n hn => by
    have h := hv n hn
    rw [e n] at h
    exact h
  have hcoh : M.toDGModule.IsCoherent := by
    refine ⟨⟨0, 0, fun n hn => (DGModule.homologyVanishes_iff_subsingleton n).2
      (hv' n (by omega))⟩, fun n => (DGModule.hasFiniteHomology_iff_finite n).2 ?_⟩
    by_cases hn : n = 0
    · subst hn
      rw [e 0] at hfin
      exact hfin
    · have := hv' n hn
      exact Module.Finite.of_finite
  obtain ⟨B⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  have hfin : M.IsRetractOfFinite :=
    isRetractOfFinite_of_isCoherent_of_smooth (fun e he a ha => B.eq_zero_of_neg he ha)
      (DGModule.hasFiniteHomology_self_of_discrete hd) hd hsm hcoh
  rw [hM]
  exact fun _ => hfin.isPerfect

variable {W' : Prestack k} (g : W' ⟶ W)

/-- Along an edge of dg points finite on `H₀` the comparison with a point above is finite. -/
theorem finite_counitHomologyIn_ring
    {G : ((SSet.truncation 2).obj (QCoh W' : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory}
    (ε : G ⋙ mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback g)) ⟶ 𝟭 _)
    {y : (dgPoints W : SSet.{u + 1}) _⦋0⦌} {z : (dgPoints W' : SSet.{u + 1}) _⦋0⦌}
    (c : Edge y ((dgPointsMap g).app _ z))
    {φ : (algebraOf ((dgPoints.algebra W).app _ y)).1 ⟶
      (algebraOf ((dgPoints.algebra W).app _ ((dgPointsMap g).app _ z))).1}
    (hφ : (dgPoints.algebra W).app _ c.edge = (algebraEdge φ).edge)
    (hs : (CommDGAlgCat.zeroHomologyMap φ).Finite)
    (M : ((SSet.truncation 2).obj (QCoh W' : SSet.{u + 1})).HomotopyCategory) :
    ((counitHomologyIn g G ε 0 (HomotopyCategory.homMk c.toTruncated)).app M).ring.hom.Finite := by
  have hR := (algebraVertex_algebraOf ((dgPoints.algebra W).app _ y)).symm
  have hS' := (algebraVertex_algebraOf
    ((dgPoints.algebra W).app _ ((dgPointsMap g).app _ z))).symm
  have hS : (dgPoints.algebra W').app _ z = _ :=
    (congrArg (fun f => f.app (op ⦋0⦌) z) (dgPointsMap_algebra g)).symm.trans hS'
  exact finite_of_equiv (sheafRingEquiv 0 hR (G.obj M)) (sheafRingEquiv 0 hS M)
    (fun r => (sheafRingEquiv_counitHomologyIn 0 g G ε c φ hR hS hS' hφ M r).symm)
    (CommDGAlgCat.finite_homologyZeroMap φ hs)

/-- **The pushforward of the structure sheaf of an affine finite over a smooth affine** is
perfect. -/
theorem isPerfectObject_of_finite {y : AffineChart W} (hy : IsStronglyInitial y.1)
    {z : AffineChart W'} (hz : IsStronglyInitial z.1)
    (hyd : ∀ n : ℤ, n ≠ 0 → (DGModule.self y.algebra.1.obj).HomologyVanishes n)
    (hzd : ∀ n : ℤ, n ≠ 0 → (DGModule.self z.algebra.1.obj).HomologyVanishes n)
    (hsm : Algebra.Smooth k y.algebra.1.zeroHomology)
    (c : Edge y.1 ((dgPointsMap g).app _ z.1))
    {φ : y.algebra.1 ⟶ (algebraOf ((dgPoints.algebra W).app _ ((dgPointsMap g).app _ z.1))).1}
    (hφ : (dgPoints.algebra W).app _ c.edge = (algebraEdge φ).edge)
    (hs : (CommDGAlgCat.zeroHomologyMap φ).Finite)
    {G : ((SSet.truncation 2).obj (QCoh W' : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory}
    (a : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback g)) ⊣ G)
    {F : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hF : HomotopyCategory.mk F = G.obj (HomotopyCategory.mk (structureSheaf W'))) :
    IsPerfectObject W F := by
  have hT := isEquivalence_toAnimated k
  have hbij : ∀ n : ℤ, Function.Bijective ((counitHomologyIn g G a.counit n
      (HomotopyCategory.homMk c.toTruncated)).app (HomotopyCategory.mk (structureSheaf W'))).map :=
    fun n => bijective_counitHomologyIn_of_initial g hT
      (isPerfectArtinStack_of_isStronglyInitial hy).1.2.1
      ⟨_, (isEquivalence_dgPoints_fst hT W').isStronglyInitial_app hz⟩ (R := Set.univ)
      (fun _ _ _ _ => trivial) (isStronglyInitial_univ hy) (isStronglyInitial_univ hz) a _ n _
  have hR : (dgPoints.algebra W).app _ y.1 = algebraVertex y.algebra :=
    (algebraVertex_algebraOf _).symm
  have hS : (dgPoints.algebra W').app _ z.1 = algebraVertex z.algebra :=
    (algebraVertex_algebraOf _).symm
  have hp : ∀ b, ((valueTuple W F y.1).obj b).toDGModule.IsPerfect := by
    refine isPerfect_valueTuple_of_finite hR hyd hsm (fun n hn => ?_) ?_ <;> rw [hF]
    · exact subsingleton_pushforward_of_bijective g a.counit (hbij n)
        (algebraVertex_algebraOf _).symm (subsingleton_homologyModule_of_discrete hzd hn)
    · exact RingModule.finite_of_bijective _ (hbij 0)
        (finite_counitHomologyIn_ring g a.counit c hφ hs _)
        (.of_surjective (LinearMap.toSpanSingleton _ _ (structureOne W' z.1))
          (bijective_smul_structureOne W' z.1).2)
  exact fun w => isPerfect_evaluation_of_edge (hy.nonempty_edge w).some hp

end SatakeTheory.MainEquivalence

end
