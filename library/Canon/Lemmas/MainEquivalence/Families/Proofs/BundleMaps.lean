import Canon.Lemmas.MainEquivalence.Families.Proofs.IdlePoints

/-!
# Maps from chains to their bundles

A chain on the curve maps to the chain of its bundle at a cut, in which nothing is modified, over
all maps to operations by which no Hecke colour acts and that start at this cut.  These maps are
natural.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsBundleMap`: maps of chains given by a map from a bundle.
* `SatakeTheory.MainEquivalence.exists_isBundleMap`: the maps from a chain to its bundles.
* `SatakeTheory.MainEquivalence.IdleLabels.ofCone`: the labels of parts of an operation.
* `SatakeTheory.MainEquivalence.exists_bundleMaps`: the maps for all parts of an operation.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory LanglandsTheory.Hecke
open SatakeTheory.ModuleFibre

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}

section Tuples

variable {A B : RootedGlobalChain.{u, u + 1} L} {t t' : IdleTuple L}

/-- A map to the chain of a tuple is given by a map from a bundle of the chain. -/
structure IsBundleMap (φ : A ⟶ t.chain) {D : GlobalCut A.chain.operation}
    (m : A.rootPoint D ⟶ t.root) : Prop where
  cut : D = (GlobalCut.start _).lift φ.chain.operation
  root : φ.root cut = m ≫ t.toStart

namespace IsBundleMap

variable {φ φ' : A ⟶ t.chain} {D : GlobalCut A.chain.operation} {m : A.rootPoint D ⟶ t.root}

/-- The map of the bundle determines the map of chains. -/
theorem unique (h : IsBundleMap φ m) (h' : IsBundleMap φ' m)
    (e : φ.chain.operation = φ'.chain.operation) : φ = φ' := by
  have hm : m.point.map = φ.chain.map := by
    have h₁ := congrArg (fun r => r.point.map) h.root
    have h₂ := congrArg BunPoint.Hom.map (φ.root_point h.cut)
    exact ((Category.comp_id _).symm.trans (congrArg (m.point.map ≫ ·) t.map_toStart.symm)).trans
      (h₁.symm.trans h₂)
  refine (IdleTuple.existsUnique_toChain φ.chain.operation h.cut m fun i => ?_).unique
    ⟨rfl, fun _ => h.root⟩ ⟨e.symm, fun _ => h'.root⟩
  exact (φ.chain.points_eq i).trans (congrArg (fun f => testHom f ≫ _) hm.symm)

/-- Composites with maps of chains. -/
theorem comp_left (h : IsBundleMap φ m) (ψ : B ⟶ A) {E : GlobalCut B.chain.operation}
    (e : E = D.lift ψ.chain.operation) : IsBundleMap (ψ ≫ φ) (ψ.root e ≫ m) := by
  have h₁ : E = (GlobalCut.start _).lift
      (RootedGlobalChain.Hom.comp ψ φ).chain.operation :=
    e.trans ((congrArg _ h.cut).trans (lift_lift _ _ _))
  exact ⟨h₁, (RootedGlobalChain.Hom.comp_root ψ φ h₁ e h.cut).trans
    ((congrArg (_ ≫ ·) h.root).trans (Category.assoc _ _ _).symm)⟩

/-- Composites with maps of tuples. -/
theorem comp_map (h : IsBundleMap φ m) (f : t ⟶ t') :
    IsBundleMap (φ ≫ (IdleTuple.chains L).map f) (m ≫ IdleTuple.Hom.root f) := by
  have h₂ := t.isIdle.subsingleton_globalCut.elim (GlobalCut.start _)
    ((GlobalCut.start _).lift (IdleTuple.existsUnique_chainMap f).choose.chain.operation)
  have h₁ : D = (GlobalCut.start _).lift
      (RootedGlobalChain.Hom.comp φ ((IdleTuple.chains L).map f)).chain.operation :=
    h.cut.trans ((congrArg _ h₂).trans (lift_lift _ _ _))
  refine ⟨h₁, (RootedGlobalChain.Hom.comp_root φ _ h₁ h.cut h₂).trans ?_⟩
  refine (congrArg (· ≫ _) h.root).trans ((Category.assoc _ _ _).trans
    ((congrArg (m ≫ ·) ?_).trans (Category.assoc _ _ _).symm))
  exact (IdleTuple.existsUnique_chainMap f).choose_spec.1.2 h₂

end IsBundleMap

end Tuples

section Points

variable {ρ σ : ModuleOperation.{u + 1}} {m : ℕ}

/-- The tuple of an operation of a bundle with a root and `m` points. -/
@[reducible] def IdleTuple.ofPoint (h : IsIdle σ) (l : Fin σ.tgt.size → Fin m)
    (y : ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin m)))).obj) : IdleTuple L :=
  ⟨σ, h, y.fst, fun a => testHom (eqToHom y.base_eq) ≫ y.snd.2 ⟨l a⟩⟩

omit [IsProper X.hom] in
/-- Tuples of bundles with points at other labels. -/
theorem IdleTuple.ofPoint_relabel (h : IsIdle σ) (l : Fin σ.tgt.size → Fin m) {m' : ℕ}
    (q : Fin m → Fin m')
    (y : ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin m')))).obj) :
    IdleTuple.ofPoint h l ((relabel L (ULift.map.{0, 0, u, u} q)).obj y) =
      IdleTuple.ofPoint h (fun a => q (l a)) y :=
  rfl

/-- **Maps from a chain to the chain of its bundle at a cut** and its points. -/
theorem exists_isBundleMap (a : (rootedCurveFibre L ρ).obj) (h : IsIdle σ) (o : ρ ⟶ σ)
    {D : GlobalCut ρ} (hD : D = (GlobalCut.start σ).lift o)
    {y : ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).obj}
    (n : (cutTuple L D).obj a ⟶ y) :
    ∃ φ : a.1 ⟶ (IdleTuple.ofPoint h (ModuleOperation.labelMap o) y).chain,
      φ.chain.operation = eqToHom a.2 ≫ o ∧ φ.chain.map = n.fst.point.map ∧
        IsBundleMap (D := cutAt ((forgetCurveRoots L ρ).obj a) D) φ n.fst := by
  have e : cutAt ((forgetCurveRoots L ρ).obj a) D = (GlobalCut.start σ).lift (eqToHom a.2 ≫ o) := by
    rw [hD]
    exact lift_lift _ _ _
  obtain ⟨φ, h₁, h₂⟩ := (IdleTuple.existsUnique_toChain
    (t := IdleTuple.ofPoint h (ModuleOperation.labelMap o) y) (eqToHom a.2 ≫ o) e n.fst fun i => by
      have h₁ : n.fst.point.map = n.snd.val ≫ eqToHom y.base_eq :=
        (Category.id_comp _).symm.trans (map_fst_eq n)
      have h₂ := congrFun n.snd.2 ⟨ModuleOperation.labelMap o i⟩
      refine (congrArg (_ ≫ ·) h₂.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
      refine congrArg (· ≫ _) ?_
      exact (PuncturedDiscData.testHom_comp _ _).symm.trans (congrArg testHom h₁.symm)).exists
  have e' : cutAt ((forgetCurveRoots L ρ).obj a) D = (GlobalCut.start σ).lift φ.chain.operation :=
    e.trans (congrArg (fun f => GlobalCut.lift f _) h₁.symm)
  refine ⟨φ, h₁, ?_, e', h₂ e'⟩
  have h₃ := congrArg (fun r => r.point.map) (h₂ e')
  exact (congrArg BunPoint.Hom.map (φ.root_point e')).symm.trans (h₃.trans
    ((congrArg (n.fst.point.map ≫ ·) (IdleTuple.map_toStart _)).trans (Category.comp_id _)))

end Points

section Images

variable {I : Type*} [Category* I] {Γ : I ⥤ ModuleOperation.{u + 1}} {ρ : ModuleOperation.{u + 1}}

/-- The labels of parts of an operation. -/
@[simps]
def IdleLabels.ofCone (h : ∀ i, IsIdle (Γ.obj i)) (t : (Functor.const I).obj ρ ⟶ Γ) :
    IdleLabels.{u} I ρ.tgt.size where
  operation := Γ
  isIdle := h
  label i := ModuleOperation.labelMap (t.app i)
  label_map f a := congrArg (fun g => ModuleOperation.labelMap g a)
    ((Category.id_comp _).symm.trans (t.naturality f))

variable {P : ClassicalPrestack k}
  (K : P.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory) {D : GlobalCut ρ}
  {Y : P.toBasedCategory ⥤ᵇ
    ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).toBasedCategory}
  (α : K.comp (cutTuple L D) ⟶ Y) (h : ∀ i, IsIdle (Γ.obj i)) (t : (Functor.const I).obj ρ ⟶ Γ)
  (hD : ∀ i, D = (GlobalCut.start _).lift (t.app i))

include hD in
/-- **Maps from chains to the chains of their bundles at a cut** are natural. -/
theorem exists_bundleMaps : ∃ w : ∀ (i : I) (x : P.obj), (K.obj x).1 ⟶
      (IdleTuple.chains L).obj (((IdleLabels.ofCone h t).tuples L).obj (i, Y.obj x)),
    (∀ i x, (w i x).chain.operation = eqToHom (K.obj x).2 ≫ t.app i ∧
      (w i x).chain.map = (α.app x).fst.point.map ∧
        IsBundleMap (D := cutAt ((forgetCurveRoots L ρ).obj (K.obj x)) D) (w i x) (α.app x).fst) ∧
    ∀ {i j : I} {x y : P.obj} (f : i ⟶ j) (g : x ⟶ y), w i x ≫
        (IdleTuple.chains L).map (((IdleLabels.ofCone h t).tuples L).map (f, Y.map g)) =
      (K.map g).1 ≫ w j y := by
  choose w h₁ h₂ h₃ using fun i x => exists_isBundleMap (K.obj x) (h i) (t.app i) (hD i) (α.app x)
  refine ⟨w, fun i x => ⟨h₁ i x, h₂ i x, h₃ i x⟩, fun {i j x y} f g => ?_⟩
  let Λ := IdleLabels.ofCone h t
  have e₁ := IsBundleMap.comp_map (t := (Λ.tuples L).obj (i, Y.obj x))
    (t' := (Λ.tuples L).obj (j, Y.obj y)) (h₃ i x) ((Λ.tuples L).map (f, Y.map g))
  have e₂ := (h₃ j y).comp_left (K.map g).1 (cutAt_lift ((forgetCurveRoots L ρ).map (K.map g)) D)
  have e₃ : rootHom (K.map g) D ≫ (α.app y).fst = (α.app x).fst ≫ (Y.map g).fst :=
    congrArg (fun m => m.fst) (α.naturality g)
  refine IsBundleMap.unique (t := (Λ.tuples L).obj (j, Y.obj y)) e₁ (e₃ ▸ e₂) ?_
  let m : (Λ.tuples L).obj (i, Y.obj x) ⟶ (Λ.tuples L).obj (j, Y.obj y) :=
    (Λ.tuples L).map (f, Y.map g)
  have e₄ : ((IdleTuple.chains L).map m).chain.operation = Γ.map f :=
    (IdleTuple.existsUnique_chainMap m).choose_spec.1.1
  have e₅ := hom_operation ((forgetCurveRoots L ρ).map (K.map g))
  refine (congrArg₂ (· ≫ ·) (h₁ i x) e₄).trans (Eq.trans ?_
    (congrArg₂ (· ≫ ·) e₅ (h₁ j y)).symm)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((t.naturality f).symm.trans
    (Category.id_comp _))).trans ?_)
  exact (congrArg (· ≫ t.app j) (eqToHom_trans _ _).symm).trans (Category.assoc _ _ _)

end Images

end SatakeTheory.MainEquivalence
