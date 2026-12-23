import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.Functions
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.LinearForms
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.TorsorSquare
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionScalars

/-!
# Linear forms on the sheaf of a representation

Let `f : Z ⟶ BG` be the quotient stack of `Spec R` by an affine group `G`, and `N` the sheaf on `BG`
of a representation `V`.  The sections of `N` over the trivial torsor are the vectors of `V`, and
the functions on the fibre of `f` there are the elements of `R`.  So a map from the pullback of `N`
to the structure sheaf of `Z` is a map of representations from `V` to the functions on `Spec R`.

## Main results

* `MainEquivalence.exists_sectionEquiv`: the sections.
* `MainEquivalence.exists_linearForm`: the maps.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat DerivedGeometry.Prestack
  DerivedGeometry.TrivialTorsors HopfAlgebra SatakeTheory SatakeTheory.CoarseFunctor LanglandsTheory
  SatakeTheory.DerivedFoundations
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry.RingModule.HasUnit

variable {k : Type u} [CommRing k] {S : Type*} [Category* S] [Preadditive S] {V : S ⥤ RingModule k}
  {O : S} {o : (V.obj O).module}

/-- The value of the identity is the unit. -/
theorem mapValue_id (h : HasUnit V o) : h.mapValue O (𝟙 O) = o := by
  rw [mapValue_apply, V.map_id, id_map]

end DerivedGeometry.RingModule.HasUnit

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y Y' : Prestack k}

/-- The values of one are bases. -/
theorem bijective_smul_sectionValue_id (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Function.Bijective fun r : (sheafValue (unitObject Y) v).ring =>
      r • sectionValue (unitObject Y) v (𝟙 (unitObject Y)) := by
  have h := (hasUnit_unitValue v).bijective_smul
  rw [← (hasUnit_unitValue v).mapValue_id] at h
  exact h

/-- The pullback of one. -/
theorem pullSection_id (g : Y' ⟶ Y) :
    pullSection g (𝟙 (unitObject Y)) = eqToHom (hoPull_obj_unitObject g).symm :=
  (congrArg (eqToHom (hoPull_obj_unitObject g).symm ≫ ·) ((hoPull g).map_id _)).trans
    (Category.comp_id _)

/-- The value of one, as a section of a pullback. -/
theorem pullbackValue_unit (g : Y' ⟶ Y) {y : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌}
    {b : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hb : (dgPointsMap g).app (op ⦋0⦌) y = b) :
    pullbackValue g (unitObject Y) hb (eqToHom (hoPull_obj_unitObject g).symm) =
      sectionValue (unitObject Y) b (𝟙 (unitObject Y)) := by
  subst hb
  have h := sectionValue_pullSection g y (𝟙 (unitObject Y))
  rw [pullSection_id] at h
  exact h

/-- The identification of the algebra of the value of a sheaf along a diagram of dg points. -/
theorem resolvedRing_nerveModulesRing_hom {J : Type (u + 1)} [Category.{u} J]
    {s : nerve J ⟶ (dgPoints Y : SSet.{u + 1})} {G : J ⥤ CommAlgCat.{u} k}
    (hs : s ≫ dgPoints.algebra Y = nerveMap G ≫ resolvedPoints k)
    (K : StableHomotopy (isStableCategory_qcoh Y)) {i : J}
    (h : IsOverResolution (s.app (op ⦋0⦌) (nerveEquiv.symm i)) (G.obj i)) (x : G.obj i) :
    CoarseFunctor.resolvedRing K h ((nerveModulesRing K.as.as hs i).hom.hom x) = x := by
  have key : ∀ {R S : CommAlgCat.{u} k} (e : R = S) (e' : S = R) (x : R),
      (eqToHom e').hom ((eqToHom e).hom x) = x := by
    rintro R _ rfl _ x
    rfl
  have e := ring_sheafValue K h
  refine (resolvedRing_apply K h _).trans ?_
  refine (congrArg (resolvedZeroHomologyEquiv (G.obj i)) (key e.symm e
    ((DerivedGeometry.Prestack.resolvedRing k (G.obj i)).hom.hom x))).trans ?_
  exact (resolvedZeroHomologyEquiv (G.obj i)).apply_symm_apply x

/-- The algebra of a diagram of resolved dg points. -/
theorem isOverResolution_of_resolved {J : Type (u + 1)} [Category.{u} J]
    {s : nerve J ⟶ (dgPoints Y : SSet.{u + 1})} {G : J ⥤ CommAlgCat.{u} k}
    (hs : s ≫ dgPoints.algebra Y = nerveMap G ≫ resolvedPoints k) (i : J) :
    IsOverResolution (s.app (op ⦋0⦌) (nerveEquiv.symm i)) (G.obj i) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) (nerveEquiv.symm i)
  have h' : (nerveMap G).app (op ⦋0⦌) (nerveEquiv.symm i) = nerveEquiv.symm (G.obj i) :=
    ComposableArrows.ext₀ rfl
  exact h.trans (congrArg ((resolvedPoints k).app (op ⦋0⦌)) h')

/-- Values of functions as sections of the pullback of the structure sheaf. -/
theorem resolvedRing_pullbackValue (g : Y' ⟶ Y) {x : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌}
    {z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hz : (dgPointsMap g).app (op ⦋0⦌) x = z)
    {A : CommAlgCat.{u} k} (hx : IsOverResolution x A) (hA : IsOverResolution z A)
    (ψ : unitObject Y' ⟶ (hoPull g).obj (unitObject Y)) {r : (sheafValue (unitObject Y) z).ring}
    (hr : pullbackValue g (unitObject Y) hz ψ =
      r • sectionValue (unitObject Y) z (𝟙 (unitObject Y))) :
    functionAt hx (ψ ≫ eqToHom (hoPull_obj_unitObject g)) =
      CoarseFunctor.resolvedRing (unitObject Y) hA r := by
  let b : End (unitObject Y') := ψ ≫ eqToHom (hoPull_obj_unitObject g)
  have hb : b ≫ eqToHom (hoPull_obj_unitObject g).symm = ψ :=
    (Category.assoc _ _ _).trans ((congrArg (ψ ≫ ·) (eqToHom_trans _ _)).trans
      (Category.comp_id ψ))
  have h := pullbackValue_comp g hz b (eqToHom (hoPull_obj_unitObject g).symm)
  rw [hb, pullbackValue_unit, hr] at h
  have h' := (bijective_smul_sectionValue_id z).1 h
  refine (resolvedRing_functionValue ((hoPull g).obj (unitObject Y)) hx b).symm.trans ?_
  exact (resolvedRing_eqToHom_ring hx hA (sheafValue_pullback_eq g (unitObject Y) hz)
    (functionValue _ x b)).symm.trans (congrArg (CoarseFunctor.resolvedRing _ hA) h'.symm)

/-- The same along a diagram of dg points. -/
theorem functionAt_eq_of_nerveModules {J : Type (u + 1)} [Category.{u} J]
    {σ : nerve J ⟶ (dgPoints Y : SSet.{u + 1})} {G : J ⥤ CommAlgCat.{u} k}
    (hσ : σ ≫ dgPoints.algebra Y = nerveMap G ≫ resolvedPoints k) (g : Y' ⟶ Y)
    {x : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} {p : J}
    (hz : (dgPointsMap g).app (op ⦋0⦌) x = σ.app (op ⦋0⦌) (nerveEquiv.symm p))
    (hx : IsOverResolution x (G.obj p)) {ψ : unitObject Y' ⟶ (hoPull g).obj (unitObject Y)}
    {e : ((nerveModules (unitObject Y).as.as σ).obj p).module}
    (he : e = sectionValue (unitObject Y) (σ.app _ (nerveEquiv.symm p)) (𝟙 _)) {r : G.obj p}
    (hr : pullbackValue g (unitObject Y) hz ψ =
      (nerveModulesRing (unitObject Y).as.as hσ p).hom.hom r • e) :
    functionAt hx (ψ ≫ eqToHom (hoPull_obj_unitObject g)) = r := by
  subst he
  have h := isOverResolution_of_resolved hσ p
  exact (resolvedRing_pullbackValue g hz hx h ψ hr).trans
    (resolvedRing_nerveModulesRing_hom hσ (unitObject Y) h r)

/-- Values of scalars, in the ring of the value of a sheaf. -/
theorem functionValue_smul (K : StableHomotopy (isStableCategory_qcoh Y))
    (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (c : k) :
    functionValue K v (c • 1) = algebraMap k (sheafValue K v).ring c := by
  obtain ⟨r, -, hr⟩ := (hasUnit_unitValue v).exists_endValue_eq (c • 1)
  have h : functionValue (unitObject Y) v (c • 1) = r :=
    (hr (𝟙 (unitObject Y))).trans (congrArg (fun f => f.ring.hom r)
      (((sheafValues Y).flip.obj (HomotopyCategory.mk v)).map_id (unitObject Y)))
  have h' := h.symm.trans (functionValue_smul_one v c)
  exact (hr (0 : unitObject Y ⟶ K)).trans ((congrArg (RingModule.Hom.ring
    (((sheafValues Y).flip.obj (HomotopyCategory.mk v)).map (0 : unitObject Y ⟶ K))).hom h').trans
      (AlgHom.commutes _ c))

/-- Values of sections of pullbacks are linear over the ground field. -/
theorem pullbackValue_smul (g : Y' ⟶ Y) (K : StableHomotopy (isStableCategory_qcoh Y))
    {y : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} {b : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hb : (dgPointsMap g).app (op ⦋0⦌) y = b) (c : k) (φ : unitObject Y' ⟶ (hoPull g).obj K) :
    pullbackValue g K hb (c • φ) =
      algebraMap k (sheafValue K b).ring c • pullbackValue g K hb φ := by
  have h : (c • (1 : End (unitObject Y'))) ≫ φ = c • φ :=
    (Linear.smul_comp _ _ _ c _ φ).trans (congrArg (c • ·) (Category.id_comp φ))
  refine (congrArg (pullbackValue g K hb) h.symm).trans ((pullbackValue_comp g hb _ φ).trans ?_)
  rw [functionValue_smul]
  exact congrArg (· • pullbackValue g K hb φ) (AlgHom.commutes _ c)

/-- The values of one along a diagram of dg points, as sections. -/
theorem exists_unitSections {J : Type (u + 1)} [Category.{u} J]
    (σ : nerve J ⟶ (dgPoints Y : SSet.{u + 1})) :
    ∃ e : ∀ p, ((nerveModules (unitObject Y).as.as σ).obj p).module,
      (∀ p, e p = sectionValue (unitObject Y) (σ.app _ (nerveEquiv.symm p)) (𝟙 _)) ∧
      (∀ {p q} (φ : p ⟶ q), ((nerveModules (unitObject Y).as.as σ).map φ).map (e p) = e q) ∧
      ∀ p, Function.Bijective fun r : ((nerveModules (unitObject Y).as.as σ).obj p).ring =>
        r • e p :=
  ⟨fun p => unitValue (σ.app _ (nerveEquiv.symm p)),
    fun p => (hasUnit_unitValue (σ.app _ (nerveEquiv.symm p))).mapValue_id.symm,
    fun φ => sheafValues_map_unitValue ((nerve.edgeMk φ).map σ),
    fun p => (hasUnit_unitValue (σ.app _ (nerveEquiv.symm p))).bijective_smul⟩

section Forms

attribute [local instance] DivisionRing.toRatAlgebra

variable {H R : Type u} [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {c : AffineCoaction k H R} {Z X' : Prestack k} {f : Z ⟶ Y} {g : Y' ⟶ Y} {a : X' ⟶ Z}
  {f' : X' ⟶ Y'} (w : a ≫ f = f' ≫ g)
  {s : nerve (TrivialTorsors k H) ⟶ (dgPoints Y : SSet.{u + 1})}
  {σ : nerve (affineAction c).QuotientPoint ⟶ (dgPoints Z : SSet.{u + 1})}

/-- **Sections of the sheaf of a representation** over the trivial torsor are its vectors. -/
theorem exists_sectionEquiv
    (hs : s ≫ dgPoints.algebra Y = nerveMap (toBase k H) ≫ resolvedPoints k)
    {y : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (hb : (dgPointsMap g).app (op ⦋0⦌) y = s.app (op ⦋0⦌) (nerveEquiv.symm (origin k H)))
    {V : Comod.{u, u, u} k H} {N : StableHomotopy (isStableCategory_qcoh Y)}
    {v : ∀ a : TrivialTorsors k H, (a.base ⊗[k] V.carrier) ≃+
      ((nerveModules N.as.as s).obj a).module}
    (hv : ∀ a (r : a.base) t, v a (r • t) = (nerveModulesRing N.as.as hs a).hom.hom r • v a t) :
    ∃ t : V.carrier ≃ₗ[k] (unitObject Y' ⟶ (hoPull g).obj N),
      ∀ x, pullbackValue g N hb (t x) = v (origin k H) (1 ⊗ₜ x) := by
  let P := AddEquiv.ofBijective (pullbackValue g N hb) (bijective_pullbackValue g N hb hy)
  let t : V.carrier ≃+ (unitObject Y' ⟶ (hoPull g).obj N) :=
    ((TensorProduct.lid k V.carrier).symm.toAddEquiv.trans (v (origin k H))).trans P.symm
  have ht : ∀ x, pullbackValue g N hb (t x) = v (origin k H) (1 ⊗ₜ x) := fun x =>
    P.apply_symm_apply _
  refine ⟨{ t with map_smul' := fun c x => P.injective ?_ }, ht⟩
  have h₁ : v (origin k H) (1 ⊗ₜ (c • x)) =
      algebraMap k ((nerveModules N.as.as s).obj (origin k H)).ring c •
        v (origin k H) (1 ⊗ₜ x) := by
    have h := hv (origin k H) (algebraMap k (origin k H).base c) (1 ⊗ₜ x)
    rw [algebraMap_smul, ← TensorProduct.tmul_smul] at h
    exact h.trans (congrArg (· • v (origin k H) (1 ⊗ₜ x))
      (AlgHom.commutes (nerveModulesRing N.as.as hs (origin k H)).hom.hom c))
  exact (ht (c • x)).trans (h₁.trans ((pullbackValue_smul g N hb c (t x)).trans
    (congrArg (_ • ·) (ht x))).symm)

/-- **Maps to the structure sheaf of the quotient** are linear on the vectors. -/
theorem exists_linearForm (hs : s ≫ dgPoints.algebra Y = nerveMap (toBase k H) ≫ resolvedPoints k)
    (hσ' : σ ≫ dgPoints.algebra Z =
      nerveMap (ActedFunctor.QuotientPoint.forget _) ≫ resolvedPoints k)
    (hσ : σ ≫ dgPointsMap f = nerveMap (affineAction c).torsorFunctor ≫ s)
    {y : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} {x : (dgPoints X' : SSet.{u + 1}) _⦋0⦌}
    (E : SSet.Edge y ((dgPointsMap f').app (op ⦋0⦌) x))
    (hb : (dgPointsMap g).app (op ⦋0⦌) y = s.app (op ⦋0⦌) (nerveEquiv.symm (origin k H)))
    (hz : (dgPointsMap a).app (op ⦋0⦌) x = σ.app (op ⦋0⦌)
      (nerveEquiv.symm ((affineAction c).atlasFunctor.obj (tautologicalPoint c))))
    (he : (dgPointsMap g).app (op ⦋1⦌) E.edge =
      s.app (op ⦋1⦌) (nerve.edgeMk (toTautologicalTorsor c)).edge)
    (hy : IsStronglyInitial y) (hx : IsOverResolution x (CommAlgCat.of k R))
    {V : Comod.{u, u, u} k H} {N : StableHomotopy (isStableCategory_qcoh Y)}
    (hN : HasComoduleValues V (nerveModules N.as.as s)) :
    ∃ t : V.carrier ≃ₗ[k] (unitObject Y' ⟶ (hoPull g).obj N),
      ∀ α : (hoPull f).obj N ⟶ unitObject Z, ∃ l : V ⟶ functionComodule c, ∀ n,
        functionAt hx (sectionImage α w (t n) ≫ eqToHom (hoPull_obj_unitObject a)) = l.1 n := by
  obtain ⟨ρ, v, hρ, hv, hv'⟩ := hN
  have hr : ∀ b, (nerveModulesRing N.as.as hs b).hom = (ρ b).hom :=
    CoarseFunctor.eq_hom_of_natural (M := nerveModules N.as.as s ⋙ RingModule.ringFunctor)
      (fun φ => nerveModulesRing_naturality N.as.as hs φ) hρ
  replace hv : ∀ a (r : a.base) t, v a (r • t) =
      (nerveModulesRing N.as.as hs a).hom.hom r • v a t := fun b r t => by
    rw [hr]
    exact hv b r t
  obtain ⟨t, ht⟩ := exists_sectionEquiv hs hy hb hv
  refine ⟨t, fun α => ?_⟩
  obtain ⟨e, he₀, he₁, he₂⟩ := exists_unitSections σ
  obtain ⟨l, hl⟩ := exists_comoduleHom (v := fun b => (v b).toAddMonoidHom)
    (fun φ => nerveModulesRing_naturality N.as.as hs φ)
    (fun φ => nerveModulesRing_naturality (unitObject Z).as.as hσ' φ)
    (nerveModulesRing_comp_nerveValuesOver hs hσ' hσ α) he₁ he₂ hv hv'
  refine ⟨l, fun n => ?_⟩
  have h := pullbackValue_sectionImage_valueAlong w E hσ (toTautologicalTorsor c) hb hz he α (t n)
  rw [ht] at h
  have h' := h.trans ((valueAlong_apply α hσ _ _).trans (hl n))
  exact functionAt_eq_of_nerveModules hσ' a hz hx (he₀ _) h'

end Forms

end MainEquivalence
