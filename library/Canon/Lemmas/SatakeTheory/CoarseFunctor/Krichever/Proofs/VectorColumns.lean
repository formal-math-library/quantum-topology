import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.CounitComposite
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.TorsorColumns

/-!
# Modules of a representation with given vectors at the trivial torsor

If the modules of a sheaf at the trivial torsors are those of a representation, its modules at all
torsors are the sections of the bundles of the representation, and vectors are the standard ones at
the trivial torsor over the field.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.representationHomology`: the modules of a representation at the trivial
  torsors.
* `SatakeTheory.CoarseFunctor.exists_torsorColumns_of_iso`: the modules at all torsors.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.TrivialTorsors DerivedGeometry.ComoduleTuple HopfAlgebra SatakeTheory.RepValue
  LanglandsTheory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]

/-- The homology in degree zero of the modules of a representation at the trivial torsors. -/
abbrev representationHomology (V : FDComod.{u, u} k H) : TrivialTorsors k H ⥤ RingModule k :=
  nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (singleTorsorModules V)) ⋙
    singleHomologyIn k 0

/-- It is that of the value of the representation. -/
theorem representationHomology_obj (V : FDComod.{u, u} k H) (a : TrivialTorsors k H) :
    (representationHomology V).obj a = (valuePair V a).ringHomologyIn 0 :=
  congrArg (SemifreePair.ringHomologyIn 0) (ofVertex_singleTorsorModules V a)

/-- A map of trivial torsors acts on the homology of a representation by a map of its values. -/
theorem exists_representationHomology_map (V : FDComod.{u, u} k H) {a a' : TrivialTorsors k H}
    (f : a ⟶ a') :
    ∃ t : valuePair V a ⟶ valuePair V a', SemifreePair.edge t =
        (torsorModules (single (degreeZero V))).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
      (representationHomology V).map f ≫ eqToHom (representationHomology_obj V a') =
        eqToHom (representationHomology_obj V a) ≫ SemifreePair.ringHomologyMapIn 0 t := by
  have key : ∀ {v v' : (singleModules k : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge v v')
      {X X' : SemifreePair k} (hX : SemifreePair.ofVertex v = X)
      (hX' : SemifreePair.ofVertex v' = X'), ∃ t : X ⟶ X', SemifreePair.edge t = e.edge.1 ∧
        SemifreePair.ringHomologyMapIn 0 (SemifreePair.edgeMap e) ≫
            eqToHom (congrArg (SemifreePair.ringHomologyIn 0) hX') =
          eqToHom (congrArg (SemifreePair.ringHomologyIn 0) hX) ≫
            SemifreePair.ringHomologyMapIn 0 t := by
    rintro v v' e X X' rfl rfl
    exact ⟨SemifreePair.edgeMap e, SemifreePair.edge_edgeMap e,
      (Category.comp_id _).trans (Category.id_comp _).symm⟩
  obtain ⟨t, ht, h⟩ := key ((nerve.edgeMk f).map (singleTorsorModules V))
    (ofVertex_singleTorsorModules V a) (ofVertex_singleTorsorModules V a')
  refine ⟨t, ht, Eq.trans (congrArg (· ≫ _) ?_) h⟩
  exact HomotopyCategory.lift_map_homMk
    (V := (truncation 2).obj (singleModules k : SSet.{u + 1}))
    (fun v => (SemifreePair.ofVertex v).ringHomologyIn 0)
    (fun e => SemifreePair.ringHomologyMapIn 0 (SemifreePair.edgeMap (SSet.Edge.ofTruncated e)))
    (fun v => SemifreePair.ringHomologyMap_edgeMap_id v)
    (fun h => ringHomologyMap_edgeMap_comp (SSet.Edge.CompStruct.ofTruncated h))
    ((nerve.edgeMk f).map (singleTorsorModules V)).toTruncated

/-- The map on the classes of the vectors of a basis. -/
theorem pairPushClass_vectorClass {V : FDComod.{u, u} k H} {n : ℕ} (b : Module.Basis (Fin n) k V)
    (r : k) {a a' : TrivialTorsors k H} {f : a ⟶ a'} {t : valuePair V a ⟶ valuePair V a'}
    (ht : SemifreePair.edge t =
      (torsorModules (single (degreeZero V))).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) (i : Fin n) :
    pairPushClass t (vectorClass V a (r • b i)) =
      ∑ l, (valueScalars V a').symm (pointHom f (V.coeff b l i)) • vectorClass V a' (r • b l) := by
  refine (bijective_valueClass V a').1 ((valueClass_pairPushClass V ht _).trans ?_)
  rw [map_sum]
  have h : ∀ l, valueClass V a' ((valueScalars V a').symm (pointHom f (V.coeff b l i)) •
      vectorClass V a' (r • b l)) =
        pointHom f (V.coeff b l i) • (degreeZero V).toExtension a'.base (r • b l) := fun l => by
    rw [valueClass_smul, valueClass_vectorClass, AlgEquiv.apply_symm_apply]
  rw [Finset.sum_congr rfl fun l _ => h l]
  have h₁ : (degreeZero V).twist (pointHom f) (b i) =
      ∑ l, pointHom f (V.coeff b l i) • (degreeZero V).toExtension a'.base (b l) :=
    (congrArg ((degreeZero V).evalTensor (pointHom f)) (FDComod.coact_basis V b i)).trans
      (map_sum _ _ _)
  refine (map_smul ((degreeZero V).twist (pointHom f)) r (b i)).trans ?_
  rw [h₁, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ => (smul_comm _ _ _).trans (congrArg (_ • ·)
    (map_smul ((degreeZero V).toExtension a'.base) r (b l)).symm)

/-- The classes of the vectors of a basis are a basis. -/
theorem bijective_sum_smul_vectorClass {V : FDComod.{u, u} k H} {n : ℕ}
    (b : Module.Basis (Fin n) k V) {r : k} (hr : r ≠ 0) (a : TrivialTorsors k H) :
    Function.Bijective fun c : Fin n → a.base =>
      ∑ i, (valueScalars V a).symm (c i) • vectorClass V a (r • b i) := by
  obtain ⟨b₀, w, hw, hw'⟩ := exists_free_vectorClass V a
  have h₁ := bijective_sum_smul_class hw'
  simp only [hw] at h₁
  have h₂ := bijective_sum_smul_of_basis (vectorClass_smul V a) b₀
    (b.isUnitSMul fun _ => isUnit_iff_ne_zero.2 hr) h₁
  simp only [Module.Basis.isUnitSMul_apply] at h₂
  exact h₂.comp (Function.Bijective.comp_left (valueScalars V a).symm.bijective)

/-- Algebras over the trivial torsors are identified with the bases in at most one way. -/
theorem eq_hom_of_natural {M : TrivialTorsors k H ⥤ CommAlgCat.{u} k}
    {θ : ∀ a : TrivialTorsors k H, a.base ⟶ M.obj a}
    (hθ : ∀ {a a' : TrivialTorsors k H} (f : a ⟶ a'), f.base ≫ θ a' = θ a ≫ M.map f)
    {α : ∀ a : TrivialTorsors k H, a.base ≅ M.obj a}
    (hα : ∀ {a a' : TrivialTorsors k H} (f : a ⟶ a'),
      f.base ≫ (α a').hom = (α a).hom ≫ M.map f) (a : TrivialTorsors k H) : θ a = (α a).hom := by
  let δ : ∀ A : CommAlgCat.{u} k, A ⟶ A := fun A =>
    θ ((ofBase k H).obj A) ≫ (α ((ofBase k H).obj A)).inv
  have hδ : ∀ A, δ A = 𝟙 A := eq_id_of_natural δ fun {A B} g => by
    have h₁ : g ≫ _ = _ := hθ ((ofBase k H).map g)
    have h₂ : g ≫ _ = _ := hα ((ofBase k H).map g)
    have h₃ := (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 h₂).trans (Category.assoc _ _ _))
    exact (Category.assoc _ _ _).trans ((congrArg (θ _ ≫ ·) h₃).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans (Category.assoc _ _ _))))
  exact ((Iso.comp_inv_eq _).1 (hδ a.base)).trans (Category.id_comp _)

/-- **The modules of a sheaf at all torsors**, from those at the trivial torsors: they are the
sections of the bundles of the representation, and the classes of the vectors of a basis at the
trivial torsor over the field are the standard sections. -/
theorem exists_torsorColumns_of_iso {Z : Prestack k} {x : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {s : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints Z : SSet.{u + 1})}
    (hs : s ≫ dgPoints.algebra Z =
      nerveMap (LocallyTrivialTorsor.forget k H) ≫ resolvedPoints k)
    {V : FDComod.{u, u} k H}
    (β : torsorClassifyingFunctor k H ⋙ nerveModules x s ≅ representationHomology V)
    {n : ℕ} (b : Module.Basis (Fin n) k V) {r : k} (hr : r ≠ 0) :
    ∃ τ : nerveModules x s ≅ torsorColumns (V.coeff b),
      (∀ T, (τ.hom.app T).ring = (nerveModulesRing x hs T).inv) ∧
      ∀ (m : ((nerveModules x s).obj ((torsorClassifyingFunctor k H).obj (origin k H))).module) i,
        (eqToHom (representationHomology_obj V (origin k H))).map
          ((β.hom.app (origin k H)).map m) = vectorClass V (origin k H) (r • b i) →
        (show columnSections (V.coeff b) (AffineTorsor.trivial k H (origin k H).base) from
          (τ.hom.app _).map m).1 = fun l =>
            (AffineTorsor.trivialisation k H (origin k H).base).toAlgHom
              (antipode k (V.coeff b l i)) := by
  let M := torsorClassifyingFunctor k H ⋙ nerveModules x s
  let g : ∀ a : TrivialTorsors k H, M.obj a ≅ (valuePair V a).ringHomologyIn 0 := fun a =>
    β.app a ≪≫ eqToIso (representationHomology_obj V a)
  have hg : ∀ {a a' : TrivialTorsors k H} (f : a ⟶ a'), ∃ t : valuePair V a ⟶ valuePair V a',
      SemifreePair.edge t =
        (torsorModules (single (degreeZero V))).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
      (g a).inv ≫ M.map f = SemifreePair.ringHomologyMapIn 0 t ≫ (g a').inv := fun {a a'} f => by
    obtain ⟨t, ht, h⟩ := exists_representationHomology_map V f
    refine ⟨t, ht, (Iso.inv_comp_eq _).2 (Eq.trans ((Iso.eq_comp_inv _).2 ?_)
      (Category.assoc _ _ _))⟩
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (β.hom.naturality f)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)
  let α : ∀ a : TrivialTorsors k H, a.base ≅ (M.obj a).ring := fun a =>
    nerveModulesRing x hs ((torsorClassifyingFunctor k H).obj a)
  have hα : ∀ {a a' : TrivialTorsors k H} (f : a ⟶ a'),
      f.base ≫ (α a').hom = (α a).hom ≫ (M.map f).ring := fun f =>
    nerveModulesRing_naturality x hs ((torsorClassifyingFunctor k H).map f)
  have hθ : ∀ a c, (g a).inv.ring.hom ((valueScalars V a).symm c) = (α a).hom.hom c := fun a c => by
    have h := eq_hom_of_natural (M := M ⋙ RingModule.ringFunctor)
      (θ := fun a => CommAlgCat.ofHom (valueScalars V a).symm.toAlgHom ≫ (g a).inv.ring)
      (fun {a a'} f => ?_) hα a
    · exact ConcreteCategory.congr_hom h c
    · obtain ⟨t, ht, h⟩ := hg f
      refine CommAlgCat.hom_ext (AlgHom.ext fun c => ?_)
      exact (congrArg (g a').inv.ring.hom (zeroHomologyMap_of_edge V ht c)).symm.trans
        (ConcreteCategory.congr_hom (congrArg RingModule.Hom.ring h) _).symm
  let w : ∀ a : TrivialTorsors k H, Fin n → (M.obj a).module := fun a i =>
    (g a).inv.map (vectorClass V a (r • b i))
  have hsum : ∀ a (c : Fin n → a.base),
      (g a).inv.map (∑ i, (valueScalars V a).symm (c i) • vectorClass V a (r • b i)) =
        ∑ i, (α a).hom.hom (c i) • w a i := fun a c =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ((g a).inv.map_smul _ _).trans
      (congrArg (· • w a i) (hθ a (c i))))
  have hb : ∀ a, Function.Bijective fun c : Fin n → a.base => ∑ i, (α a).hom.hom (c i) • w a i :=
    fun a => by
    have h₁ := (RingModule.bijective_map_of_isIso (g a).inv).comp
      (bijective_sum_smul_vectorClass b hr a)
    refine (congrArg Function.Bijective (funext fun c => ?_)).mp h₁
    exact hsum a c
  have hw : ∀ {a a' : TrivialTorsors k H} (f : a ⟶ a') (i : Fin n),
      (M.map f).map (w a i) =
        ∑ l, (α a').hom.hom (pointHom f (V.coeff b l i)) • w a' l := fun {a a'} f i => by
    obtain ⟨t, ht, h⟩ := hg f
    refine (congrArg (fun φ => RingModule.Hom.map φ (vectorClass V a (r • b i))) h).trans ?_
    exact (congrArg (g a').inv.map (pairPushClass_vectorClass b r ht i)).trans (hsum a' _)
  obtain ⟨τ, h₁, h₂⟩ := exists_iso_torsorColumns (M := nerveModules x s) (nerveModulesRing x hs) w
    (fun f => nerveModulesRing_naturality x hs f) hw hb (FDComod.isComatrix_coeff V b)
    fun f => isSemilinearBaseChange_nerveModules x hs f
  refine ⟨τ, h₁, fun m i hm => ?_⟩
  obtain rfl : m = w (origin k H) i :=
    (congrArg (fun φ => RingModule.Hom.map φ m) (g (origin k H)).hom_inv_id).symm.trans
      (congrArg (g (origin k H)).inv.map hm)
  exact h₂ (origin k H) i

end SatakeTheory.CoarseFunctor

end
