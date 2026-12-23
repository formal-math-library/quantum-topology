import Canon.Lemmas.MainEquivalence.Families.Proofs.BundleMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences

/-!
# Bundles with points as all chains without modifications

A bundle with a root, with points of the curve for the labels of an operation by which no Hecke
colour acts, has a chain over this operation.  Maps of these chains are maps of the bundles with
their points, and there are no other chains.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IdleTuple.bijective_map_chains`: maps of the chains.
* `SatakeTheory.MainEquivalence.IdleLabels.chainsAt`: the chains over one operation.
* `SatakeTheory.MainEquivalence.IdleLabels.isPointEquivalence_chainsAt`: these are all chains.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry
  LanglandsTheory.Hecke SatakeTheory.ModuleFibre

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}

omit [IsProper X.hom] in
/-- Maps of bundles with roots are maps of bundles with points if the points correspond. -/
theorem exists_hom_fst_eq {ι : Type u} {a b : ((squareRootGerbe L).prod (pointsStack X ι)).obj}
    (r : a.fst ⟶ b.fst) (h : ∀ j, testHom (eqToHom b.base_eq) ≫ b.snd.2 j =
      testHom r.point.map ≫ testHom (eqToHom a.base_eq) ≫ a.snd.2 j) : ∃ f : a ⟶ b, f.fst = r := by
  refine ⟨⟨r, ⟨eqToHom a.base_eq ≫ r.point.map ≫ eqToHom b.base_eq.symm, funext fun j => ?_⟩, ?_⟩,
    rfl⟩
  · have e₁ : testHom (eqToHom b.base_eq.symm) ≫ testHom (eqToHom b.base_eq) = 𝟙 _ :=
      (PuncturedDiscData.testHom_comp _ _).symm.trans ((congrArg testHom
        ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))).trans (PuncturedDiscData.testHom_id _))
    have e₂ : testHom (eqToHom a.base_eq ≫ r.point.map ≫ eqToHom b.base_eq.symm) =
        testHom (eqToHom b.base_eq.symm) ≫ testHom r.point.map ≫ testHom (eqToHom a.base_eq) :=
      (PuncturedDiscData.testHom_comp _ _).trans ((congrArg (· ≫ _)
        (PuncturedDiscData.testHom_comp _ _)).trans (Category.assoc _ _ _))
    refine (congrArg (· ≫ a.snd.2 j) e₂).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (h j).symm)).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans (Category.id_comp _))
  · refine (congrArg (r.point.map ≫ ·) (LanglandsTheory.BunPicard.prod_iso_hom_eq b)).trans
      (Eq.trans ?_ (congrArg (· ≫ _) (LanglandsTheory.BunPicard.prod_iso_hom_eq a).symm))
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _)
      ((eqToHom_trans a.base_eq.symm a.base_eq).trans (eqToHom_refl _ rfl)).symm).trans
        (Category.assoc _ _ _))

/-- **Maps of chains without modifications** are maps of their tuples. -/
theorem IdleTuple.bijective_map_chains (s t : IdleTuple L) :
    Function.Bijective ((chains L).map : (s ⟶ t) → (s.chain ⟶ t.chain)) := by
  have hs := s.isIdle.subsingleton_globalCut
  refine ⟨fun f g e => ?_, fun φ => ?_⟩
  · obtain ⟨hf, hf'⟩ := (existsUnique_chainMap f).choose_spec.1
    obtain ⟨hg, hg'⟩ := (existsUnique_chainMap g).choose_spec.1
    have e' : (existsUnique_chainMap f).choose = (existsUnique_chainMap g).choose := e
    rw [← e'] at hg hg'
    have h := hs.elim (GlobalCut.start _)
      ((GlobalCut.start _).lift (existsUnique_chainMap f).choose.chain.operation)
    exact Hom.ext (hf.symm.trans hg) ((cancel_mono t.toStart).1 ((hf' h).symm.trans (hg' h)))
  · have h := hs.elim (GlobalCut.start _) ((GlobalCut.start _).lift φ.chain.operation)
    let v := inv t.toStart
    have hv : v.point.map = 𝟙 _ := by
      have h := congrArg (fun m => m.point.map) (IsIso.hom_inv_id t.toStart)
      exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) t.map_toStart.symm).trans h)
    let r : s.root ⟶ t.root := s.toStart ≫ φ.root h ≫ v
    have hr : r.point.map = φ.chain.map :=
      (congrArg₂ (· ≫ ·) s.map_toStart (congrArg₂ (· ≫ ·)
        (congrArg BunPoint.Hom.map (φ.root_point h)) hv)).trans
          ((Category.id_comp _).trans (Category.comp_id _))
    have hp (i) : t.points i = testHom r.point.map ≫
        s.points (ModuleOperation.labelMap φ.chain.operation i) :=
      hr ▸ φ.chain.points_eq i
    refine ⟨⟨φ.chain.operation, r, hp⟩, ?_⟩
    refine (existsUnique_chainMap _).unique (existsUnique_chainMap _).choose_spec.1
      ⟨rfl, fun h' => ?_⟩
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm
    exact congrArg (s.toStart ≫ ·) ((Category.comp_id _).symm.trans
      (congrArg (φ.root h ≫ ·) (IsIso.inv_hom_id t.toStart).symm))

namespace IdleLabels

variable {I : Type*} [Category* I] {m : ℕ} (Λ : IdleLabels.{u} I m) (i : I)

variable (L) in
/-- The tuples of one operation. -/
@[reducible] def tuplesAt : ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin m)))).obj ⥤
    IdleTuple L :=
  CategoryTheory.Prod.sectR i _ ⋙ Λ.tuples L

theorem tuplesAt_comp_fst : (Λ.tuplesAt L i ⋙ IdleTuple.chains L) ⋙ rootedCurveBase L ⋙
    CategoryTheory.Prod.fst _ _ = (Functor.const _).obj (Λ.operation.obj i) := by
  have e := congrArg (Λ.tuplesAt L i ⋙ · ⋙ CategoryTheory.Prod.fst _ _)
    (IdleTuple.chains_comp_base (L := L))
  refine Eq.trans e (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => ?_)
  exact heq_of_eq (Λ.operation.map_id i)

variable (L) in
/-- **The chains over one operation** of bundles with roots and `m` points. -/
def chainsAt : ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin m)))).toBasedCategory ⥤ᵇ
    (rootedCurveFibre L (Λ.operation.obj i)).toBasedCategory where
  toFunctor := Functor.Fiber.inducedFunctor (Λ.tuplesAt_comp_fst i)
  w := congrArg (Λ.tuplesAt L i ⋙ · ⋙ CategoryTheory.Prod.snd _ _)
    (IdleTuple.chains_comp_base (L := L))

variable {Λ i}

/-- **If all points are at the labels of the operation**, these are all its chains. -/
theorem isPointEquivalence_chainsAt (h : Function.Bijective (Λ.label i)) :
    IsPointEquivalence (Λ.chainsAt L i) where
  bijective_map a b := by
    refine ⟨fun f g e => ?_, fun ψ => ?_⟩
    · have e' : (IdleTuple.chains L).map ((Λ.tuplesAt L i).map f) =
        (IdleTuple.chains L).map ((Λ.tuplesAt L i).map g) := congrArg Subtype.val e
      have e₁ : f.fst = g.fst := congrArg IdleTuple.Hom.root
        ((IdleTuple.bijective_map_chains _ _).1 e')
      refine ClassicalPrestack.FiberProductPoint.Hom.ext e₁ (CategoryOfElements.ext _ _ _ ?_)
      have e₂ := (map_fst_eq f).symm.trans ((congrArg (fun m => _ ≫
        BunPoint.Hom.map (SquareRootPoint.Hom.point m)) e₁).trans (map_fst_eq g))
      exact (cancel_mono (eqToHom b.base_eq)).1 e₂
    · obtain ⟨g, hg⟩ := (IdleTuple.bijective_map_chains ((Λ.tuplesAt L i).obj a)
        ((Λ.tuplesAt L i).obj b)).2 ψ.1
      have hψ : (rootedCurveBase L ⋙ CategoryTheory.Prod.fst _ _).IsHomLift (𝟙 (Λ.operation.obj i))
        ψ.1 := ψ.2
      have hg₁ : IdleTuple.Hom.operation g = 𝟙 _ := by
        have h₁ := IsHomLift.fac' (rootedCurveBase L ⋙ CategoryTheory.Prod.fst _ _)
          (𝟙 (Λ.operation.obj i)) ψ.1
        have h₂ : ψ.1.chain.operation = IdleTuple.Hom.operation g :=
          (congrArg (fun φ => φ.chain.operation) hg).symm.trans
            (IdleTuple.existsUnique_chainMap g).choose_spec.1.1
        exact h₂.symm.trans (h₁.trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
          ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))))
      obtain ⟨f, hf⟩ := exists_hom_fst_eq (a := a) (b := b) (IdleTuple.Hom.root g) fun j => by
        obtain ⟨l, rfl⟩ : ∃ l, ⟨Λ.label i l⟩ = j := (h.2 j.down).imp fun _ => congrArg ULift.up
        have e := IdleTuple.Hom.points_eq g l
        rw [hg₁] at e
        exact e
      refine ⟨f, Subtype.ext (Eq.trans ?_ hg)⟩
      exact congrArg (IdleTuple.chains L).map (IdleTuple.Hom.ext
        ((Λ.operation.map_id i).trans hg₁.symm) hf)
  reachesPoints y := by
    let σ := Λ.operation.obj i
    have hD := (Λ.isIdle i).subsingleton_globalCut
    have key (l : Fin σ.tgt.size → Fin σ.tgt.size) (hl : l = ModuleOperation.labelMap (𝟙 σ)) :
        ∃ φ : y.1 ⟶ (IdleTuple.ofPoint (Λ.isIdle i) l ((startFunctor L σ).obj y)).chain,
          φ.chain.operation = eqToHom y.2 ∧ φ.chain.map = 𝟙 _ := by
      subst hl
      obtain ⟨φ, h₁, h₂, -⟩ := exists_isBundleMap y (Λ.isIdle i) (𝟙 σ) (D := GlobalCut.start σ)
        (hD.elim _ _) (𝟙 ((startFunctor L σ).obj y))
      exact ⟨φ, h₁.trans (Category.comp_id _), h₂⟩
    let e := Equiv.ofBijective _ h
    obtain ⟨φ, h₁, h₂⟩ := key (fun a => e.symm (e a)) (funext e.symm_apply_apply)
    let z := (ModuleFibre.relabel L (ULift.map.{0, 0, u, u} e.symm)).obj ((startFunctor L σ).obj y)
    let ψ : y ⟶ (Λ.chainsAt L i).obj z :=
      ⟨φ, IsHomLift.of_fac' _ _ _ y.2 rfl (h₁.trans (by simp; rfl))⟩
    have hψ : (rootedCurveFibre L σ).p.IsHomLift (𝟙 ((rootedCurveFibre L σ).p.obj y)) ψ :=
      IsHomLift.of_fac' _ _ _ rfl rfl (h₂.trans (by simp; rfl))
    have := LanglandsTheory.BunPicard.isIso_of_isHomLift_id _ ψ (R := (rootedCurveFibre L σ).p.obj y)
    exact ⟨z, inv ψ, IsHomLift.lift_id_inv_isIso _ _ ψ⟩

end IdleLabels

end SatakeTheory.MainEquivalence

end
