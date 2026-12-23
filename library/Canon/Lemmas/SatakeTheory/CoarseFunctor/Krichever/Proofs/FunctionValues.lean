import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.Proofs.CoverDetection
import Canon.Lemmas.DerivedGeometry.SmoothDescent.NerveModules
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.CanonicalScalars
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FramedModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SectionValues

/-!
# Values of functions at dg points over ordinary algebras

At a dg point over the resolution of an ordinary algebra `A` the value of a sheaf is a module over
`A`, and the value of a function is an element of `A`.  The identification of the ring with `A` is
natural in maps of dg points and does not depend on the sheaf.  For the points of a classifying
stack that torsors give it is the only identification natural in the torsor.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.resolvedRing`: the ring of the value of a sheaf.
* `SatakeTheory.CoarseFunctor.functionAt`: the value of a function.
* `SatakeTheory.CoarseFunctor.functionAt_pullFunction`: values are natural.
* `SatakeTheory.CoarseFunctor.resolvedRing_map`: maps of dg points over the identity of an algebra.
* `SatakeTheory.CoarseFunctor.ring_torsorColumns_iso`: the points of torsors.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat DerivedGeometry.Prestack
open DerivedGeometry.TrivialTorsors HopfAlgebra LanglandsTheory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Rings

variable {k : Type u} [CommRing k]

/-- The rings of the images of points. -/
theorem mapHo_comp_pointRingFunctor {X Z B : SSet.{u + 1}} (f : X ⟶ Z) (q : Z ⟶ B)
    (π : B ⟶ nerve (CommAlgCat.{u} k)) :
    mapHo f ⋙ pointRingFunctor π q = pointRingFunctor π (f ≫ q) :=
  HomotopyCategory.functor_ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An element of an algebra is its image in an equal one. -/
theorem heq_eqToHom_hom {R S : CommAlgCat.{u} k} (e : R = S) (x : R) : x ≍ (eqToHom e).hom x := by
  subst e
  rfl

/-- The rings of the points of dg points depend on their algebras alone. -/
theorem mapHo_point_comp_pointRingFunctor (Y : Prestack k) :
    mapHo (dgPoints.point Y) ⋙ pointRingFunctor (animatedAlgebras.piZero k) Y.proj =
      mapHo (dgPoints.algebra Y) ⋙ pointRingFunctor (animatedAlgebras.piZero k) (toAnimated k) := by
  rw [mapHo_comp_pointRingFunctor, mapHo_comp_pointRingFunctor]
  exact congrArg _ (isPullback_dgPoints Y).w

variable [Algebra ℚ k] {Y : Prestack k} {v v₁ : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- Elements of `H₀` of equal algebras are equal if their components are. -/
theorem heq_of_componentsEquiv_symm_heq {a b : (DGAlgebra k) _⦋0⦌} (h : a = b)
    {y : (algebraOf a).1.zeroHomology} {z : (algebraOf b).1.zeroHomology}
    (hy : (componentsEquiv a).symm y ≍ (componentsEquiv b).symm z) : y ≍ z := by
  subst h
  exact heq_of_eq ((componentsEquiv a).symm.injective (eq_of_heq hy))

/-- The identifications with the rings of the points agree at dg points over one algebra. -/
theorem sheafPointRing_heq (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (h : (dgPoints.algebra Y).app _ v = (dgPoints.algebra Y).app _ v₁)
    {x : pointRing (animatedAlgebras.piZero k) Y.proj ((dgPoints.point Y).app _ v)}
    {x₁ : pointRing (animatedAlgebras.piZero k) Y.proj ((dgPoints.point Y).app _ v₁)}
    (hx : x ≍ x₁) : (sheafPointRing F v).hom.hom x ≍ (sheafPointRing F v₁).hom.hom x₁ := by
  refine (sheafPointRing_hom_heq F v x).trans (HEq.trans ?_ (sheafPointRing_hom_heq F v₁ x₁).symm)
  refine heq_of_componentsEquiv_symm_heq h ?_
  refine (componentsEquiv_symm_heq v _).trans (HEq.trans ?_ (componentsEquiv_symm_heq v₁ _).symm)
  exact (heq_of_eq ((dgPoints.pointRingEquiv v).apply_symm_apply x)).trans
    (hx.trans (heq_of_eq ((dgPoints.pointRingEquiv v₁).apply_symm_apply x₁).symm))

/-- Over an identity of algebras maps of dg points are identities on the rings of the values. -/
theorem heq_sheafPointHomology_map_ring (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (h : (dgPoints.algebra Y).app _ v = (dgPoints.algebra Y).app _ v₁)
    (φ : (HomotopyCategory.mk v :
      ((truncation 2).obj (dgPoints Y : SSet.{u + 1})).HomotopyCategory) ⟶ HomotopyCategory.mk v₁)
    (hφ : ∃ e, (mapHo (dgPoints.algebra Y)).map φ = eqToHom e)
    (r : ((sheafPointHomology F).obj (HomotopyCategory.mk v)).ring) :
    r ≍ ((sheafPointHomology F).map φ).ring.hom r := by
  obtain ⟨e, he⟩ : ∃ e, (mapHo (dgPoints.point Y) ⋙
      pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map φ = eqToHom e := by
    obtain ⟨e, he⟩ := hφ
    refine ⟨?_, (Functor.congr_hom (mapHo_point_comp_pointRingFunctor Y) φ).trans ?_⟩
    rotate_left
    rw [Functor.comp_map, he, eqToHom_map, eqToHom_trans, eqToHom_trans]
  obtain ⟨x, rfl⟩ : ∃ x, (sheafPointRing F v).hom.hom x = r :=
    ⟨(sheafPointRing F v).inv.hom r, ConcreteCategory.congr_hom (sheafPointRing F v).inv_hom_id r⟩
  have key : ∀ {R S R' S' : CommAlgCat.{u} k} {a : R ⟶ S} {b : S ⟶ S'} {c : R ⟶ R'} {d : R' ⟶ S'}
      (_ : a ≫ b = c ≫ d) (x : R), b.hom (a.hom x) = d.hom (c.hom x) :=
    fun h x => ConcreteCategory.congr_hom h x
  have hn : (mapHo (dgPoints.point Y) ⋙
      pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map φ ≫ (sheafPointRing F v₁).hom =
      (sheafPointRing F v).hom ≫ ((sheafPointHomology F).map φ).ring :=
    (sheafPointRingIso F).hom.naturality φ
  rw [he] at hn
  have hx := key hn x
  have h₁ := sheafPointRing_heq F h (heq_eqToHom_hom e x)
  exact h₁.trans (heq_of_eq hx)

end Rings

section Torsors

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The base of a torsor is a part of the functions on it. -/
theorem injective_tautologicalMap_base (T : LocallyTrivialTorsor k H) :
    Function.Injective (tautologicalMap T).base.hom :=
  ((RingHom.faithfullyFlat_algebraMap_iff (R := T.base) (S := T.torsor.A)).2
    T.torsor.isTorsor.faithfullyFlat).injective

/-- A natural family of endomorphisms of the bases of all torsors is the identity. -/
theorem base_eq_id_of_natural [Infinite k] (δ : ∀ T : LocallyTrivialTorsor k H, T.base ⟶ T.base)
    (hδ : ∀ {T T' : LocallyTrivialTorsor k H} (f : T ⟶ T'), δ T ≫ f.base = f.base ≫ δ T')
    (T : LocallyTrivialTorsor k H) : δ T = 𝟙 T.base := by
  have h := eq_id_of_natural
    (fun A => δ ((torsorClassifyingFunctor k H).obj ((ofBase k H).obj A)))
    (fun f => hδ ((torsorClassifyingFunctor k H).map ((ofBase k H).map f)))
    (CommAlgCat.of k T.torsor.A)
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => injective_tautologicalMap_base T ?_)
  have h' := (hδ (tautologicalMap T)).trans ((congrArg ((tautologicalMap T).base ≫ ·) h).trans
    (Category.comp_id _))
  exact ConcreteCategory.congr_hom h' x

end Torsors

variable {k : Type u} [Field k] [CharZero k] {Y Y' : Prestack k}
  {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {v' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌}
  {A A' : CommAlgCat.{u} k}

/-- The dg point `v` lies over the resolution of `A`. -/
abbrev IsOverResolution (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (A : CommAlgCat.{u} k) : Prop :=
  (dgPoints.algebra Y).app (op ⦋0⦌) v = (resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm A)

/-- The dg algebra of a resolution. -/
theorem algebraOf_resolvedPoints :
    algebraOf ((resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm A)) = resolvedObj k A :=
  rfl

/-- The ring of the value of a sheaf at a dg point over the resolution of `A` is `A`. -/
def resolvedRing (K : StableHomotopy (isStableCategory_qcoh Y)) (h : IsOverResolution v A) :
    (sheafValue K v).ring ≃+* A :=
  (CommAlgCat.algEquivOfIso (eqToIso (congrArg (fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} =>
    CommAlgCat.of k R.1.zeroHomology) ((alg_sheafPair K.as.as v).trans
      ((congrArg algebraOf h).trans algebraOf_resolvedPoints))))).toRingEquiv.trans
        (resolvedZeroHomologyEquiv A)

section Ring

variable (K : StableHomotopy (isStableCategory_qcoh Y)) (h : IsOverResolution v A)

include h in
/-- The ring is `H₀` of the resolution. -/
theorem ring_sheafValue :
    (sheafValue K v).ring = CommAlgCat.of k (resolvedObj k A).1.zeroHomology :=
  congrArg (fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => CommAlgCat.of k R.1.zeroHomology)
    ((alg_sheafPair K.as.as v).trans (congrArg algebraOf h))

/-- The identification in two steps. -/
theorem resolvedRing_apply (r : (sheafValue K v).ring) :
    resolvedRing K h r = resolvedZeroHomologyEquiv A ((eqToHom (ring_sheafValue K h)).hom r) :=
  rfl

variable {K} {K' : StableHomotopy (isStableCategory_qcoh Y')} (h' : IsOverResolution v' A)

/-- The identification of equal rings. -/
theorem resolvedRing_eqToHom (e : (sheafValue K v).ring = (sheafValue K' v').ring)
    (r : (sheafValue K v).ring) :
    resolvedRing K' h' ((eqToHom e).hom r) = resolvedRing K h r := by
  rw [resolvedRing_apply, resolvedRing_apply]
  exact congrArg _ (congrArg (fun f => f.hom r) (eqToHom_trans e (ring_sheafValue K' h')))

/-- The identification of the rings of equal values. -/
theorem resolvedRing_eqToHom_ring (e : sheafValue K v = sheafValue K' v')
    (r : (sheafValue K v).ring) :
    resolvedRing K' h' ((eqToHom e).ring.hom r) = resolvedRing K h r := by
  have e₁ : (eqToHom e).ring = eqToHom (congrArg RingModule.ring e) := by
    rw [← RingModule.ringFunctor_map, eqToHom_map]
    rfl
  rw [e₁]
  exact resolvedRing_eqToHom h h' (congrArg RingModule.ring e) r

/-- Equal elements of the rings of values are equal in `A`. -/
theorem resolvedRing_congr {r : (sheafValue K v).ring} {r' : (sheafValue K' v').ring}
    (hr : r ≍ r') : resolvedRing K' h' r' = resolvedRing K h r := by
  have e : (sheafValue K v).ring = (sheafValue K' v').ring :=
    (ring_sheafValue K h).trans (ring_sheafValue K' h').symm
  have e' : (eqToHom e).hom r = r' := eq_of_heq ((heq_eqToHom_hom e r).symm.trans hr)
  exact (congrArg (resolvedRing K' h') e'.symm).trans (resolvedRing_eqToHom h h' e r)

end Ring

/-- Maps of sheaves are identities on the rings of the values. -/
theorem exists_ring_map_eq {K K' : StableHomotopy (isStableCategory_qcoh Y)} (x : K ⟶ K')
    (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ e : (sheafValue K v).ring = (sheafValue K' v).ring,
      (((sheafValues Y).map x).app (HomotopyCategory.mk v)).ring = eqToHom e := by
  have key : ∀ W, pointHomology Y = W →
      ∃ e : ((W.obj (HomotopyCategory.mk v)).obj K).ring =
        ((W.obj (HomotopyCategory.mk v)).obj K').ring,
        ((W.obj (HomotopyCategory.mk v)).map x).ring = eqToHom e := by
    rintro _ rfl
    have hR := algebra_eq_pointAlgebra Y v
    exact ⟨(sheafHomology_ring hR K).trans (sheafHomology_ring hR K').symm,
      ((eqToHom_comp_iff _ _ _).1 (homologyAt_map_ring hR x)).trans (eqToHom_trans _ _)⟩
  exact key _ (pointHomology_eq Y)

/-- **The value of a function** at a dg point over the resolution of `A`. -/
def functionAt (h : IsOverResolution v A) : End (unitObject Y) →+* A :=
  (resolvedRing (unitObject Y) h).toRingHom.comp (functionValue (unitObject Y) v)

/-- At a strongly initial point the functions are the elements of `A`. -/
theorem bijective_functionAt (hv : IsStronglyInitial v) (h : IsOverResolution v A) :
    Function.Bijective (functionAt h) :=
  (resolvedRing (unitObject Y) h).bijective.comp (bijective_functionValue (unitObject Y) hv)

/-- The value of a function in the ring of any sheaf. -/
theorem resolvedRing_functionValue (K : StableHomotopy (isStableCategory_qcoh Y))
    (h : IsOverResolution v A) (a : End (unitObject Y)) :
    resolvedRing K h (functionValue K v a) = functionAt h a := by
  obtain ⟨r, -, hr⟩ := (hasUnit_unitValue v).exists_endValue_eq a
  obtain ⟨e, he⟩ := exists_ring_map_eq (0 : unitObject Y ⟶ K) v
  have h₁ : functionValue K v a = (eqToHom e).hom r :=
    (hr (0 : unitObject Y ⟶ K)).trans (congrArg (fun f => f.hom r) he)
  have h₂ : functionValue (unitObject Y) v a = r :=
    (hr (𝟙 (unitObject Y))).trans (congrArg (fun f => f.ring.hom r)
      (((sheafValues Y).flip.obj (HomotopyCategory.mk v)).map_id (unitObject Y)))
  exact (congrArg (resolvedRing K h) h₁).trans ((resolvedRing_eqToHom h h e r).trans
    (congrArg (resolvedRing (unitObject Y) h) h₂.symm))

/-- On `H₀` a map of dg algebras over the edge of resolutions of `m` is `m`. -/
theorem resolvedZeroHomologyEquiv_zeroHomologyMap
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : R = resolvedObj k A)
    (hS : S = resolvedObj k A') {m : A ⟶ A'} (φ : R.1 ⟶ S.1) (h : (algebraEdge φ).edge =
      (resolvedPoints k).app (op ⦋1⦌) (nerve.edgeMk m).edge) (r : R.1.zeroHomology) :
    resolvedZeroHomologyEquiv A' ((eqToHom (congrArg
        (fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => CommAlgCat.of k R.1.zeroHomology)
          hS)).hom (CommDGAlgCat.zeroHomologyMap φ r)) =
      m.hom (resolvedZeroHomologyEquiv A ((eqToHom (congrArg
        (fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => CommAlgCat.of k R.1.zeroHomology)
          hR)).hom r)) := by
  subst hR hS
  obtain rfl : φ = resolutionMap ((degreeZeroAlgebras k).map m) :=
    eq_of_algebraEdge_eq (h.trans (resolvedPoints_app_edgeMk m))
  exact resolvedZeroHomologyEquiv_natural m r

/-- **The identification of the rings is natural** in maps of dg points. -/
theorem resolvedRing_sheafValueMap (K : StableHomotopy (isStableCategory_qcoh Y))
    {v₁ : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (h : IsOverResolution v A)
    (h₁ : IsOverResolution v₁ A') {m : A ⟶ A'} (E : SSet.Edge v v₁)
    (hE : (dgPoints.algebra Y).app (op ⦋1⦌) E.edge =
      (resolvedPoints k).app (op ⦋1⦌) (nerve.edgeMk m).edge) (r : (sheafValue K v).ring) :
    resolvedRing K h₁ ((sheafValueMap K E).ring.hom r) = m.hom (resolvedRing K h r) := by
  have e : (sheafValueMap K E).ring.hom r =
      CommDGAlgCat.zeroHomologyMap (SemifreePair.algMap (sheafEdge K.as.as E)) r :=
    congrArg (fun f => f.ring.hom r) (sheafPointHomology_map_homMk K.as.as E)
  rw [resolvedRing_apply, resolvedRing_apply, e]
  exact resolvedZeroHomologyEquiv_zeroHomologyMap
    ((alg_sheafPair K.as.as v).trans (congrArg algebraOf h))
    ((alg_sheafPair K.as.as v₁).trans (congrArg algebraOf h₁))
    (SemifreePair.algMap (sheafEdge K.as.as E)) ((algebraEdge_sheafEdge K.as.as E).trans hE) r

/-- **Values of functions are natural.** -/
theorem functionAt_pullFunction (h : IsOverResolution v A) (h' : IsOverResolution v' A')
    {g : Y' ⟶ Y} {m : A ⟶ A'} (E : SSet.Edge v ((dgPointsMap g).app (op ⦋0⦌) v'))
    (hE : (dgPoints.algebra Y).app (op ⦋1⦌) E.edge =
      (resolvedPoints k).app (op ⦋1⦌) (nerve.edgeMk m).edge) (a : End (unitObject Y)) :
    functionAt h' (pullFunction g a) = m.hom (functionAt h a) := by
  have h₁ : IsOverResolution ((dgPointsMap g).app (op ⦋0⦌) v') A' :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra g) (op ⦋0⦌)) v').trans h'
  have e₁ := resolvedRing_functionValue ((hoPull g).obj (unitObject Y)) h' (pullFunction g a)
  have e₂ := resolvedRing_eqToHom_ring h' h₁ (sheafValue_pullback g (unitObject Y) v')
    (functionValue _ v' (pullFunction g a))
  have e₃ := functionValue_pullFunction g (unitObject Y) v' a
  have e₄ := sheafValueMap_functionValue (unitObject Y) E a
  have e₅ := resolvedRing_sheafValueMap (unitObject Y) h h₁ E hE (functionValue _ v a)
  exact e₁.symm.trans (e₂.symm.trans ((congrArg (resolvedRing (unitObject Y) h₁)
    (e₃.trans e₄.symm)).trans e₅))

/-- The identification of the rings along maps over the identity of an algebra. -/
theorem resolvedRing_map (K : StableHomotopy (isStableCategory_qcoh Y))
    {v₁ : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (h : IsOverResolution v A) (h₁ : IsOverResolution v₁ A)
    (φ : (HomotopyCategory.mk v :
      ((truncation 2).obj (dgPoints Y : SSet.{u + 1})).HomotopyCategory) ⟶ HomotopyCategory.mk v₁)
    (hφ : ∃ e, (mapHo (dgPoints.algebra Y)).map φ = eqToHom e) (r : (sheafValue K v).ring) :
    resolvedRing K h₁ (RingModule.Hom.ring ((sheafPointHomology K.as.as).map φ) |>.hom r) =
      resolvedRing K h r :=
  resolvedRing_congr h h₁ (heq_sheafPointHomology_map_ring K.as.as (h.trans h₁.symm) φ hφ r)

section Classifying

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
  {s : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints BG : SSet.{u + 1})}
  (hs : s ≫ dgPoints.algebra BG = nerveMap (LocallyTrivialTorsor.forget k H) ≫ resolvedPoints k)

include hs in
/-- The dg point of a torsor lies over the resolution of its base. -/
theorem isOverResolution_torsor (T : LocallyTrivialTorsor k H) :
    IsOverResolution (s.app (op ⦋0⦌) (nerveEquiv.symm T)) T.base := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) (nerveEquiv.symm T)
  exact h.trans (congrArg ((resolvedPoints k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))

/-- The identification of the ring at a torsor is that along the diagram of all torsors. -/
theorem resolvedRing_nerveModulesRing (K : StableHomotopy (isStableCategory_qcoh BG))
    (T : LocallyTrivialTorsor k H) (x : T.base) :
    resolvedRing K (isOverResolution_torsor hs T) ((nerveModulesRing K.as.as hs T).hom.hom x) =
      x := by
  have key : ∀ {R S : CommAlgCat.{u} k} (e : R = S) (e' : S = R) (x : R),
      (eqToHom e').hom ((eqToHom e).hom x) = x := by
    rintro R _ rfl _ x
    rfl
  have e := ring_sheafValue K (isOverResolution_torsor hs T)
  refine (resolvedRing_apply K (isOverResolution_torsor hs T) _).trans ?_
  refine (congrArg (resolvedZeroHomologyEquiv T.base) (key e.symm e
    ((DerivedGeometry.Prestack.resolvedRing k T.base).hom.hom x))).trans ?_
  exact (resolvedZeroHomologyEquiv T.base).apply_symm_apply x

/-- **The rings of the columns of torsors are identified in one way.** -/
theorem ring_torsorColumns_iso {K : StableHomotopy (isStableCategory_qcoh BG)} {n : ℕ}
    {c : Fin n → Fin n → H}
    (τ : nerveToHo ⋙ mapHomotopyCategory ((SSet.truncation 2).map s) ⋙
      sheafPointHomology K.as.as ≅ torsorColumns c) (T : LocallyTrivialTorsor k H)
    (r : (sheafValue K (s.app (op ⦋0⦌) (nerveEquiv.symm T))).ring) :
    (τ.hom.app T).ring.hom r = resolvedRing K (isOverResolution_torsor hs T) r := by
  have h := base_eq_id_of_natural
    (fun T => (nerveModulesRing K.as.as hs T).hom ≫ (τ.hom.app T).ring) (fun {T T'} f => by
      have key : ∀ {A A' B B' : CommAlgCat.{u} k} {g : A ⟶ A'} {p : B ⟶ B'} {a : A ⟶ B}
          {a' : A' ⟶ B'} {t : B ⟶ A} {t' : B' ⟶ A'}, g ≫ a' = a ≫ p → p ≫ t' = t ≫ g →
          (a ≫ t) ≫ g = g ≫ a' ≫ t' := by
        intro A A' B B' g p a a' t t' h₁ h₂
        rw [Category.assoc, ← h₂, reassoc_of% h₁]
      exact key (nerveModulesRing_naturality K.as.as hs f)
        (congrArg RingModule.Hom.ring (τ.hom.naturality f))) T
  obtain ⟨x, rfl⟩ : ∃ x, (nerveModulesRing K.as.as hs T).hom.hom x = r :=
    ⟨(nerveModulesRing K.as.as hs T).inv.hom r,
      ConcreteCategory.congr_hom (nerveModulesRing K.as.as hs T).inv_hom_id r⟩
  exact (ConcreteCategory.congr_hom h x).trans (resolvedRing_nerveModulesRing hs K T x).symm

end Classifying

end SatakeTheory.CoarseFunctor

end
