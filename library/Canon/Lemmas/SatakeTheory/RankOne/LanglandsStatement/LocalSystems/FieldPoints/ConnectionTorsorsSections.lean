import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.PointwiseDescent
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.TransportConnection

/-!
# Torsors at the classical points of the de Rham space are those of a connection

Let `X` be a smooth separated curve in characteristic zero.  A functor from the classical points
of its de Rham space to the torsors under `Spec H` that lies over `B ↦ R ⊗ B` is the family of
torsors of a bundle with connection on `X_R`: the torsors descend to `X × Spec R` with an
equivariant transport along close points, hence with a connection, whose transport it is.

## Main results

* `LanglandsStatement.exists_connectionTorsors_iso`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DeRhamCrystal
  SatakeTheory.RankOne.DeRhamCrystal
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open scoped TensorProduct

namespace SatakeTheory.RankOne.LanglandsStatement

open SatakeTheory.RankOne

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- A locally trivial torsor, read over an algebra equal to its own. -/
theorem exists_iso_of_base_eq (a : LocallyTrivialTorsor k H) {C : CommAlgCat.{u} k}
    (h : C = a.base) :
    ∃ (U : HopfAlgebra.AffineTorsor k H C) (hU : U.IsLocallyTrivial)
      (e : (⟨C, U, hU⟩ : LocallyTrivialTorsor k H) ≅ a),
      (LocallyTrivialTorsor.forget k H).map e.hom = eqToHom h := by
  subst h
  exact ⟨a.torsor, a.isLocallyTrivial, Iso.refl a, rfl⟩

variable {R : CommAlgCat.{u} k} {S : ReductionPoint X ⥤ LocallyTrivialTorsor k H}

/-- A functor to torsors over the tensor products is isomorphic to one of torsors over them. -/
theorem exists_torsors_of_functor
    (hS : S ⋙ LocallyTrivialTorsor.forget k H =
      Functor.prod' ((Functor.const _).obj R) (ReductionPoint.forget X) ⋙
        MonoidalCategory.tensor (CommAlgCat.{u} k)) :
    ∃ (U : ∀ x : ReductionPoint X, HopfAlgebra.AffineTorsor k H (pointValues x R))
      (hU : ∀ x, (U x).IsLocallyTrivial)
      (e : ∀ x, (⟨pointValues x R, U x, hU x⟩ : LocallyTrivialTorsor k H) ≅ S.obj x),
      (∀ x, (LocallyTrivialTorsor.forget k H).map (e x).hom =
        eqToHom (Functor.congr_obj hS x).symm) ∧
      ∀ {x y : ReductionPoint X} (f : x ⟶ y),
        ((e x).hom ≫ S.map f ≫ (e y).inv).base =
          CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k R) f.1.hom.hom) := by
  choose U hU e he using fun x : ReductionPoint X =>
    exists_iso_of_base_eq (S.obj x) (C := pointValues x R) (Functor.congr_obj hS x).symm
  refine ⟨U, hU, e, he, fun {x y} f => ?_⟩
  have hy : (LocallyTrivialTorsor.forget k H).map (e y).inv =
      eqToHom (Functor.congr_obj hS y) := by
    have key : ∀ {A B : CommAlgCat.{u} k} (i : A ≅ B) (h : A = B), i.hom = eqToHom h →
        i.inv = eqToHom h.symm := by
      rintro A _ i rfl hi
      simpa [hi] using i.hom_inv_id
    exact key ((LocallyTrivialTorsor.forget k H).mapIso (e y)) _ (he y)
  change (LocallyTrivialTorsor.forget k H).map ((e x).hom ≫ S.map f ≫ (e y).inv) = _
  rw [Functor.map_comp, Functor.map_comp, he x, hy,
    show (LocallyTrivialTorsor.forget k H).map (S.map f) = _ from Functor.congr_hom hS f]
  have cancel : ∀ {A A' B B' : CommAlgCat.{u} k} (h : A = A') (h' : A' = A) (g : B = B')
      (g' : B' = B) (φ : A ⟶ B),
      eqToHom h ≫ (eqToHom h' ≫ φ ≫ eqToHom g) ≫ eqToHom g' = φ := fun h _ g _ φ => by
    subst h g
    simp
  exact cancel _ _ _ _ _

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]

/-- **A functor of torsors over the tensor products at the classical points is that of a bundle
with connection.** -/
theorem exists_connectionTorsors_iso (R : CommAlgCat.{u} k)
    (S : ReductionPoint X ⥤ LocallyTrivialTorsor k H)
    (hS : S ⋙ LocallyTrivialTorsor.forget k H =
      Functor.prod' ((Functor.const _).obj R) (ReductionPoint.forget X) ⋙
        MonoidalCategory.tensor (CommAlgCat.{u} k)) :
    ∃ (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
      (hA : A.toBunPoint.algebra = R)
      (η : Functor.prod' ((Functor.const _).obj A) (𝟭 (ReductionPoint X)) ⋙
        connectionTorsors k H X ≅ S),
      ∀ x, (LocallyTrivialTorsor.forget k H).map (η.hom.app x) =
        eqToHom ((congrArg (fun T : CommAlgCat.{u} k =>
            (MonoidalCategory.tensor (CommAlgCat.{u} k)).obj (T, (ReductionPoint.forget X).obj x))
          hA).trans (Functor.congr_obj hS x).symm) := by
  obtain ⟨U, hU, e, he, hbase⟩ := exists_torsors_of_functor hS
  have hG := isAffineHom_group (k := k) (H := H)
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hfp : ∀ x, Algebra.FinitePresentation (R ⊗[k] x.1.obj) (U x).A := fun x =>
    (U x).isTorsor.finitePresentation
  -- the maps of the torsors
  let M : ∀ {x y : ReductionPoint X} (f : x ⟶ y),
      (⟨pointValues x R, U x, hU x⟩ : LocallyTrivialTorsor k H) ⟶ ⟨pointValues y R, U y, hU y⟩ :=
    fun {x y} f => (e x).hom ≫ S.map f ≫ (e y).inv
  let φ : ∀ {x y : ReductionPoint X} (f : x ⟶ y), HopfAlgebra.AffineTorsor.Hom
      (Algebra.TensorProduct.map (AlgHom.id k R) f.1.hom.hom) (U x) (U y) := fun {x y} f =>
    ⟨(M f).map.toAlgHom, (M f).map.isEquivariant, fun b => by
      rw [(M f).map.map_algebraMap, show (M f).base = _ from hbase f]
      rfl⟩
  have hφid : ∀ x, (φ (𝟙 x)).toAlgHom = AlgHom.id k (U x).A := fun x => by
    change (M (𝟙 x)).map.toAlgHom = _
    rw [show M (𝟙 x) = 𝟙 _ by simp [M]]
    rfl
  have hφcomp : ∀ {x y z : ReductionPoint X} (f : x ⟶ y) (g : y ⟶ z),
      (φ (f ≫ g)).toAlgHom = (φ g).toAlgHom.comp (φ f).toAlgHom := fun {x y z} f g => by
    change (M (f ≫ g)).map.toAlgHom = _
    rw [show M (f ≫ g) = M f ≫ M g by simp [M]]
    rfl
  choose ν hν using fun (x y : ReductionPoint X) (f : x ⟶ y) =>
    (SchemeTorsor.isModel_ofAlgebra (U x).isAlgebraCoaction
      (U x).isTorsor).exists_mapOver_of_algHom
        (SchemeTorsor.isModel_ofAlgebra (U y).isAlgebraCoaction (U y).isTorsor)
        (φ f).toAlgHom (φ f).map_algebraMap (φ f).isEquivariant
  have hν' : ∀ {x y : ReductionPoint X} (f : x ⟶ y),
      (ν x y f).hom = algHomEquivSpec (φ f).toAlgHom := fun {x y} f =>
    (hν x y f).trans ((Category.id_comp _).trans (Category.comp_id _))
  let F : PointwiseTorsors X ((Spec (.of H)).asOver (Spec (.of k))) R :=
    { obj := fun x => SchemeTorsor.ofAlgebra (U x).isAlgebraCoaction (U x).isTorsor
      map := fun {x y} f => ν x y f
      map_id := fun x => by
        rw [hν', hφid, algHomEquivSpec_id]
        rfl
      map_comp := fun {x y z} f g => by
        rw [hν', hν', hν', hφcomp, algHomEquivSpec_comp]
        rfl }
  -- the bundle with connection
  obtain ⟨P, τ, E, hτ, hagree⟩ := F.exists_transport
  obtain ⟨C, hC⟩ := Transport.exists_extendsConnection hτ
  let A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨⟨R, P⟩, C⟩
  have hτA : connectionTransport A = τ :=
    Transport.eq_of_extendsConnection (extendsConnection_connectionTransport A) hC
  -- the torsors as restrictions of the bundle
  let m₀ : ∀ x, SchemeTorsor.MapOver (𝟙 _) (F.obj x) (P.pullback (parameterLift x R)) := fun x =>
    (SchemeTorsor.MapOver.ofPullback P (parameterLift x R)).lift (E x) (𝟙 _)
      (Category.id_comp (parameterLift x R))
  have hm₀ : ∀ x, IsIso (m₀ x).hom := fun x =>
    IsPullback.isIso_fst_of_isIso (m₀ x).isPullback inferInstance
  let r : ∀ x, AffineRestriction A.toBunPoint.torsor (parameterLift x A.toBunPoint.algebra) :=
    fun x =>
      have := hm₀ x
      ⟨U x, (asIso (m₀ x).hom).symm, SchemeTorsor.isModel_of_mapOver (U x) (m₀ x)⟩
  have hr : ∀ x, (r x).point = (E x).hom := fun x =>
    SchemeTorsor.MapOver.lift_hom_fst (SchemeTorsor.MapOver.ofPullback P (parameterLift x R)) (E x)
      (𝟙 _) (Category.id_comp (parameterLift x R))
  let m := (𝟙 A : A ⟶ A).toBunHom.torsor
  have hm : m.hom = 𝟙 _ := rfl
  have hmap : ∀ {x y : ReductionPoint X} (f : x ⟶ y),
      IsTransported (connectionTransport A) m (r x) (r y) (φ f) := fun {x y} f h => by
    have e₁ : (r y).point ≫ m.hom = 𝟙 (F.obj y).tot ≫ (E y).hom := by
      rw [hm, Category.comp_id, Category.id_comp, hr]
    have e₂ : algHomEquivSpec (IsScalarTower.toAlgHom k (pointValues y R) (U y).A) ≫
        algHomEquivSpec (Algebra.TensorProduct.map (AlgHom.id k R) f.1.hom.hom) ≫
          parameterLift x R =
        (𝟙 (F.obj y).tot ≫ (F.map f).hom) ≫ (F.obj x).proj ≫ parameterLift x R := by
      rw [Category.id_comp]
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ parameterLift x R)
        (F.map f).isPullback.w.symm)).trans (Category.assoc _ _ _)
    have h' : IsParameterClose (U y).A ((𝟙 (F.obj y).tot ≫ (E y).hom) ≫ P.proj)
        ((𝟙 (F.obj y).tot ≫ (F.map f).hom) ≫ (F.obj x).proj ≫ parameterLift x R) :=
      (congrArg₂ (IsParameterClose (U y).A) (congrArg (· ≫ P.proj) e₁) e₂).mp h
    refine Eq.trans ?_ (((connectionTransport A).map_congr (h := h) e₁ e₂ (h' := h')).trans
      ((congrArg (fun σ : Transport P.proj fun T _ _ a b => IsParameterClose T a b =>
        σ.map _ _ h') hτA).trans (hagree f (𝟙 _) h'))).symm
    refine (congrArg (_ ≫ ·) (hr x)).trans ?_
    exact congrArg (· ≫ (E x).hom) ((hν' f).symm.trans (Category.id_comp _).symm)
  have hc := fun {x y : ReductionPoint X} (f : x ⟶ y) =>
    isParameterClose_parameterLift A.toBunPoint.algebra (𝟙 A : A ⟶ A).toBunHom.map f
  have hψid : ∀ (x : ReductionPoint X) s, Algebra.TensorProduct.map (AlgHom.id k R)
      (𝟙 x : x ⟶ x).1.hom.hom s = s := fun x s =>
    DFunLike.congr_fun Algebra.TensorProduct.map_id s
  choose θ hθ using fun x => exists_isTransported (m := m)
    (fun p a b h h' => Transport.map_act_parameter (extendsConnection_connectionTransport A)
      p a b h h') (pointRestriction A x) (r x) (hc (𝟙 x))
  let θ' : ∀ x, (connectionTorsors k H X).obj (A, x) ≅
      (⟨pointValues x R, U x, hU x⟩ : LocallyTrivialTorsor k H) := fun x =>
    { hom := ⟨CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k R)
        (𝟙 x : x ⟶ x).1.hom.hom), θ x⟩
      inv := ⟨CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k R)
        (𝟙 x : x ⟶ x).1.hom.hom), (θ x).inv (hψid x)⟩
      hom_inv_id := LocallyTrivialTorsor.Hom.ext
        (CommAlgCat.hom_ext (AlgHom.ext fun s => (hψid x _).trans (hψid x s)))
        (AlgHom.ext fun a => (θ x).inv_apply_apply (hψid x) a)
      inv_hom_id := LocallyTrivialTorsor.Hom.ext
        (CommAlgCat.hom_ext (AlgHom.ext fun s => (hψid x _).trans (hψid x s)))
        (AlgHom.ext fun a => (θ x).apply_inv_apply (hψid x) a) }
  refine ⟨A, rfl, NatIso.ofComponents (fun x => θ' x ≪≫ e x) fun {x y} f => ?_, fun x => ?_⟩
  · have hσ : ∀ {T : Type u} [CommRing T] [Algebra k T]
        (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A.toBunPoint.torsor.tot) b
        (h : IsParameterClose T (p ≫ A.toBunPoint.torsor.proj) b) (h'),
        (connectionTransport A).map (p ≫ m.hom)
          (b ≫ X ◁ (algSpec (CommRingCat.of k)).map (𝟙 A : A ⟶ A).toBunHom.map.op) h' =
          (connectionTransport A).map p b h ≫ m.hom := fun p b h h' =>
      Transport.map_mapOver_parameter (m := m) (extendsConnection_connectionTransport A)
        (extendsConnection_connectionTransport A) (𝟙 A : A ⟶ A).comm p b h h'
    have hmm : m.hom = m.hom ≫ m.hom := by rw [hm, Category.comp_id]
    let ψ := Algebra.TensorProduct.map (AlgHom.id k R) f.1.hom.hom
    have hψ₁ : ∀ s, ψ s = Algebra.TensorProduct.map (AlgHom.id k R) (𝟙 y : y ⟶ y).1.hom.hom
        (ψ s) := fun s => (hψid y _).symm
    have hψ₂ : ∀ s, ψ s = ψ (Algebra.TensorProduct.map (AlgHom.id k R)
        (𝟙 x : x ⟶ x).1.hom.hom s) := fun s => congrArg ψ (hψid x s).symm
    have h₁ := (isTransported_connectionTorsors_map ((𝟙 A, f) : (A, x) ⟶ (A, y))).comp hσ hmm
      (ψ'' := ψ) hψ₁ (hc f) (hc (𝟙 y)) (hθ y)
    have h₂ := (hθ x).comp hσ hmm (ψ'' := ψ) hψ₂ (hc (𝟙 x)) (hc f) (hmap f)
    have key : (connectionTorsors k H X).map ((𝟙 A, f) : (A, x) ⟶ (A, y)) ≫ (θ' y).hom =
        (θ' x).hom ≫ M f := by
      refine LocallyTrivialTorsor.Hom.ext ?_ ?_
      · change CommAlgCat.ofHom _ ≫ CommAlgCat.ofHom _ = CommAlgCat.ofHom _ ≫ (M f).base
        rw [show (M f).base = _ from hbase f]
        exact CommAlgCat.hom_ext (AlgHom.ext fun s => (hψ₁ s).symm.trans (hψ₂ s))
      · exact congrArg HopfAlgebra.AffineTorsor.Hom.toAlgHom (h₁.unique (hc f) h₂)
    change (connectionTorsors k H X).map ((𝟙 A, f) : (A, x) ⟶ (A, y)) ≫ (θ' y).hom ≫ (e y).hom =
      ((θ' x).hom ≫ (e x).hom) ≫ S.map f
    rw [reassoc_of% key]
    simp [M]
  · change (LocallyTrivialTorsor.forget k H).map ((θ' x).hom ≫ (e x).hom) = _
    rw [Functor.map_comp, he, show (LocallyTrivialTorsor.forget k H).map (θ' x).hom = 𝟙 _ from
      CommAlgCat.hom_ext (AlgHom.ext (hψid x))]
    exact Category.id_comp _

end SatakeTheory.RankOne.LanglandsStatement

end
