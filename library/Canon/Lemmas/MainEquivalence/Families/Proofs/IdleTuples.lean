import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.StartEquivalence

/-!
# Chains of a bundle with points

A bundle with a square root of a line, with points of the curve for the labels of an operation by
which no Hecke colour acts, is a chain of this operation in which nothing is modified.  These chains
are functorial, and maps to them are maps to their bundle.

## Main definitions and results

* `SatakeTheory.MainEquivalence.existsUnique_toIdle`: maps to chains in which nothing is modified.
* `SatakeTheory.MainEquivalence.IdleTuple`: bundles with roots and points.
* `SatakeTheory.MainEquivalence.IdleTuple.chains`: their chains.
* `SatakeTheory.MainEquivalence.IdleTuple.existsUnique_toChain`: maps to these chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry LanglandsTheory.Hecke
open SatakeTheory.ModuleFibre

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}

/-- The start of an operation by which no Hecke colour acts restricts to every node. -/
theorem start_le_of_isIdle {ρ : ModuleOperation.{u + 1}} (h : IsIdle ρ) (n : GlobalNode ρ) :
    (GlobalCut.start ρ).1 ≤ n :=
  start_le_of_inputs_eq_empty (Set.subset_empty_iff.1 (n.inputs_subset.trans h.le))

/-- **Maps to a chain without modifications** are maps to its bundle. -/
theorem existsUnique_toIdle {A B : RootedGlobalChain.{u, u + 1} L} (hB : IsIdle B.chain.operation)
    (o : A.chain.operation ⟶ B.chain.operation) {D : GlobalCut A.chain.operation}
    (hD : D = (GlobalCut.start B.chain.operation).lift o)
    (m : A.rootPoint D ⟶ B.rootPoint (GlobalCut.start _))
    (hp : ∀ i, B.chain.points i =
      testHom m.point.map ≫ A.chain.points (ModuleOperation.labelMap o i)) :
    ∃! φ : A ⟶ B, φ.chain.operation = o ∧
      ∀ h : D = (GlobalCut.start _).lift φ.chain.operation, φ.root h = m := by
  have := hB.subsingleton_globalCut
  obtain ⟨f, hf, hm⟩ := exists_chainHom (start_le_of_isIdle hB) o hD m.point hp
  subst hf
  refine ⟨⟨f, fun {D' c} h => RootedGlobalChain.castPoint (h.trans ((congrArg _
    (Subsingleton.elim c _)).trans hD.symm)) ≫ m ≫ RootedGlobalChain.castPoint
      (Subsingleton.elim _ c), fun {D' c} h => ?_⟩, ⟨rfl, fun h => ?_⟩, ?_⟩
  · obtain rfl := Subsingleton.elim (GlobalCut.start _) c
    obtain rfl := h.trans hD.symm
    exact (congrArg SquareRootPoint.Hom.point ((Category.id_comp _).trans
      (Category.comp_id m))).trans (hm _).symm
  · exact (Category.id_comp _).trans (Category.comp_id m)
  · rintro φ ⟨h₁, h₂⟩
    have hD' : D = (GlobalCut.start _).lift φ.chain.operation := hD.trans (by rw [h₁])
    refine RootedGlobalChain.Hom.ext' (chainHom_ext (start_le_of_isIdle hB) h₁ hD'.le hD.le
      ((φ.root_point hD').symm.trans ((congrArg SquareRootPoint.Hom.point (h₂ hD')).trans
        (hm _).symm))) fun {D' c} h h' => ?_
    obtain rfl := Subsingleton.elim (GlobalCut.start _) c
    obtain rfl := h'.trans hD.symm
    exact congrArg SquareRootPoint.Hom.root ((h₂ h).trans
      ((Category.id_comp _).trans (Category.comp_id m)).symm)

variable (L) in
/-- A bundle with a root, and points of the curve with the labels of an operation by which no Hecke
colour acts. -/
structure IdleTuple : Type (u + 1) where
  /-- The operation. -/
  operation : ModuleOperation.{u + 1}
  isIdle : IsIdle operation
  /-- The bundle with its root. -/
  root : SquareRootPoint L
  /-- The points. -/
  points : Fin operation.tgt.size → (testScheme root.point.algebra ⟶ X)

namespace IdleTuple

/-- A map to a part of the operation and a map of bundles with roots, with points that
correspond. -/
@[ext]
structure Hom (s t : IdleTuple L) : Type u where
  /-- The map of operations. -/
  operation : s.operation ⟶ t.operation
  /-- The map of bundles with roots. -/
  root : s.root ⟶ t.root
  points_eq (i) : t.points i =
    testHom root.point.map ≫ s.points (ModuleOperation.labelMap operation i)

instance category : Category.{u} (IdleTuple L) where
  Hom := Hom
  id t := ⟨𝟙 _, 𝟙 _, fun i => ((congrArg (· ≫ t.points i)
    (PuncturedDiscData.testHom_id t.root.point.algebra)).trans (Category.id_comp _)).symm⟩
  comp f g := ⟨f.operation ≫ g.operation, f.root ≫ g.root, fun i => by
    rw [g.points_eq, f.points_eq, ← Category.assoc]
    exact congrArg (· ≫ _) (PuncturedDiscData.testHom_comp _ _).symm⟩
  id_comp f := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

section Chain

variable (t : IdleTuple L)

/-- The chain of the bundle of a tuple. -/
@[reducible] def bundleChain : GlobalChain.{u, u + 1} X G :=
  LanglandsTheory.SingleBundle.constantBundle t.points t.root.point.torsor

/-- Its bundles have roots. -/
theorem exists_root (c : GlobalCut t.bundleChain.operation) :
    ∃ (R : RootAt L (t.bundleChain.cutBundle c.1 c.2)) (m : t.root ⟶ R.point),
      m.point.map = 𝟙 _ := by
  obtain ⟨n, hn⟩ := LanglandsTheory.SingleBundle.exists_toCut t.points t.root.point.torsor c.1 c.2
  obtain ⟨R, m, hm⟩ := exists_rootAt_push t.root n
  exact ⟨R, m, (congrArg BunPoint.Hom.map hm).trans hn⟩

/-- **The chain of a tuple.** -/
def chain : RootedGlobalChain.{u, u + 1} L where
  chain := t.bundleChain
  root c := (t.exists_root c).choose.root
  invertible c := (t.exists_root c).choose.invertible
  square c := (t.exists_root c).choose.square
  square_surjective c := (t.exists_root c).choose.square_surjective

/-- Its bundle is that of the tuple. -/
def toStart : t.root ⟶ t.chain.rootPoint (GlobalCut.start _) :=
  (t.exists_root (GlobalCut.start _)).choose_spec.choose

theorem map_toStart : t.toStart.point.map = 𝟙 _ :=
  (t.exists_root (GlobalCut.start _)).choose_spec.choose_spec

instance : IsIso t.toStart :=
  have : (squareRootGerbe L).p.IsHomLift (𝟙 t.root.point.algebra) t.toStart :=
    IsHomLift.of_fac' _ _ _ rfl rfl (t.map_toStart.trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  LanglandsTheory.BunPicard.isIso_of_isHomLift_id (squareRootGerbe L) (R := t.root.point.algebra)
    t.toStart

variable {t}

/-- **Maps to the chain of a tuple** are maps to its bundle. -/
theorem existsUnique_toChain {A : RootedGlobalChain.{u, u + 1} L}
    (o : A.chain.operation ⟶ t.operation) {D : GlobalCut A.chain.operation}
    (hD : D = (GlobalCut.start t.operation).lift o) (m : A.rootPoint D ⟶ t.root)
    (hp : ∀ i, t.points i = testHom m.point.map ≫ A.chain.points (ModuleOperation.labelMap o i)) :
    ∃! φ : A ⟶ t.chain, φ.chain.operation = o ∧
      ∀ h : D = (GlobalCut.start _).lift φ.chain.operation, φ.root h = m ≫ t.toStart := by
  refine existsUnique_toIdle (B := t.chain) t.isIdle o hD (m ≫ t.toStart) fun i => ?_
  exact (hp i).trans (congrArg (fun f => testHom f ≫ _) ((Category.comp_id _).symm.trans
    (congrArg (m.point.map ≫ ·) t.map_toStart.symm)))

end Chain

/-- The map of chains of a map of tuples. -/
theorem existsUnique_chainMap {s t : IdleTuple L} (f : s ⟶ t) :
    ∃! φ : s.chain ⟶ t.chain, φ.chain.operation = f.operation ∧
      ∀ h : GlobalCut.start _ = (GlobalCut.start _).lift φ.chain.operation,
        s.toStart ≫ φ.root h = f.root ≫ t.toStart := by
  have := s.isIdle.subsingleton_globalCut
  have h₀ : (inv s.toStart).point.map = 𝟙 _ := by
    have h := congrArg (fun m => m.point.map) (IsIso.hom_inv_id s.toStart)
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) s.map_toStart.symm).trans h)
  obtain ⟨φ, hφ, hu⟩ := existsUnique_toChain (A := s.chain) (t := t) f.operation
    (D := GlobalCut.start _) (this.elim _ _) (inv s.toStart ≫ f.root) fun i =>
      (f.points_eq i).trans (congrArg (fun g => testHom g ≫ _) ((Category.id_comp _).symm.trans
        (congrArg (· ≫ f.root.point.map) h₀.symm)))
  refine ⟨φ, ⟨hφ.1, fun h => ?_⟩, fun ψ hψ => hu ψ ⟨hψ.1, fun h => ?_⟩⟩
  · rw [hφ.2 h, Category.assoc, IsIso.hom_inv_id_assoc]
  · rw [Category.assoc, ← hψ.2 h, IsIso.inv_hom_id_assoc]

variable (L) in
/-- **The chains of tuples**, functorially. -/
def chains : IdleTuple L ⥤ RootedGlobalChain.{u, u + 1} L where
  obj := chain
  map f := (existsUnique_chainMap f).choose
  map_id t := ((existsUnique_chainMap (𝟙 t)).choose_spec.2 (𝟙 t.chain) ⟨rfl, fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm⟩).symm
  map_comp {s t r} f g := by
    obtain ⟨hf, hf'⟩ := (existsUnique_chainMap f).choose_spec.1
    obtain ⟨hg, hg'⟩ := (existsUnique_chainMap g).choose_spec.1
    refine ((existsUnique_chainMap (f ≫ g)).choose_spec.2 _ ⟨congrArg₂ (· ≫ ·) hf hg,
      fun h => ?_⟩).symm
    have h₁ := s.isIdle.subsingleton_globalCut.elim (GlobalCut.start _)
      ((GlobalCut.start _).lift (existsUnique_chainMap f).choose.chain.operation)
    have h₂ := t.isIdle.subsingleton_globalCut.elim (GlobalCut.start _)
      ((GlobalCut.start _).lift (existsUnique_chainMap g).choose.chain.operation)
    have e : (show s.chain ⟶ r.chain from (existsUnique_chainMap f).choose ≫
      (existsUnique_chainMap g).choose).root h = _ := RootedGlobalChain.Hom.comp_root _ _ h h₁ h₂
    exact (congrArg (s.toStart ≫ ·) e).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hf' h₁)).trans ((Category.assoc _ _ _).trans
        ((congrArg (f.root ≫ ·) (hg' h₂)).trans (Category.assoc _ _ _).symm))))

variable (L) in
/-- The operation and the algebra of a tuple. -/
def base : IdleTuple L ⥤ ModuleOperation.{u + 1} × CommAlgCat.{u} k where
  obj t := (t.operation, t.root.point.algebra)
  map f := (Hom.operation f, (Hom.root f).point.map)

/-- They are those of the chain. -/
theorem chains_comp_base : chains L ⋙ rootedCurveBase L = base L := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun s t f => heq_of_eq (Prod.ext ?_ ?_)
  · exact (existsUnique_chainMap f).choose_spec.1.1
  · have h := s.isIdle.subsingleton_globalCut.elim (GlobalCut.start _)
      ((GlobalCut.start _).lift (existsUnique_chainMap f).choose.chain.operation)
    have e := congrArg (fun m => m.point.map) ((existsUnique_chainMap f).choose_spec.1.2 h)
    have e' := congrArg BunPoint.Hom.map ((existsUnique_chainMap f).choose.root_point h)
    refine (e'.symm.trans (Category.id_comp _).symm).trans ((congrArg (· ≫ _)
      s.map_toStart.symm).trans (e.trans ?_))
    exact (congrArg (f.root.point.map ≫ ·) t.map_toStart).trans (Category.comp_id _)

end IdleTuple

end SatakeTheory.MainEquivalence
