/-
Filtrations of the comodules of `O_q(SL_n)` by Weyl modules.
-/
import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.Tilting.DualTilting
import Canon.Lemmas.Tilting.TensorFiltration
import Canon.Lemmas.VerlindeSL.TiltingModules.TorusWeights
import Canon.Lemmas.VerlindeSL.TiltingModules.WeylComodule
import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# Weyl filtrations of comodules

* `VerlindeSL.exists_chain_iff_hasWeylFiltration`: a comodule of `O_q(SL_(n+1))` has a filtration by
  comodules whose quotients are Weyl modules exactly when its representation of the restricted
  quantum group of type `A_n` has a Weyl filtration.
* `VerlindeSL.isTilting_toRep_iff`: this representation is a tilting module exactly when those of
  the comodule and of its dual have Weyl filtrations.
-/

open CategoryTheory MonoidalCategory QuantumGroup Tilting

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- **Weyl filtrations.**  Let `P` be the class of the comodules of `O_q(SL_(n+1))` whose
representation is a Weyl module.  A comodule has a filtration by comodules with quotients in `P`
exactly when its representation has a Weyl filtration. -/
theorem exists_chain_iff_hasWeylFiltration {P : FDComod ℂ (OqSL ℂ q (n + 1)).1 → Prop}
    (hP : ∀ W, P W ↔ ∃ x : Fin n → ℤ, (CartanDatum.typeA n).IsDominant x ∧
      ∃ e : WeylModule (CartanDatum.typeA n) ℂ q x ≃ₗ[ℂ] W,
        Hopf.IsRepHom (WeylModule.action (CartanDatum.typeA n) ℂ q x) ((toRep q n).obj W).ρ
          e.toLinearMap) (X : FDComod ℂ (OqSL ℂ q (n + 1)).1) :
    (∃ (m : ℕ) (F : Fin (m + 1) → FDComod ℂ (OqSL ℂ q (n + 1)).1),
      Subsingleton (F 0) ∧ Nonempty (F (Fin.last m) ≅ X) ∧
        ∀ k : Fin m, ∃ (W : FDComod ℂ (OqSL ℂ q (n + 1)).1) (f : F k.castSucc ⟶ F k.succ)
          (g : F k.succ ⟶ W), P W ∧ Function.Injective (FDComod.Hom.toLinearMap f) ∧
            Function.Exact (FDComod.Hom.toLinearMap f) (FDComod.Hom.toLinearMap g) ∧
            Function.Surjective (FDComod.Hom.toLinearMap g)) ↔
      letI : Module (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ q)
        ((toRep q n).obj X).V := Module.compHom _ ((toRep q n).obj X).ρ.toRingHom
      HasWeylFiltration (CartanDatum.typeA n) ℂ q ((toRep q n).obj X).V := by
  let A := RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ q
  let _ (M : Hopf.FDRep ℂ A) : Module A M.V := Module.compHom M.V M.ρ.toRingHom
  have (M : Hopf.FDRep ℂ A) : IsScalarTower ℂ A M.V := ⟨fun c a v => by
    change M.ρ (c • a) v = c • M.ρ a v
    rw [map_smul, LinearMap.smul_apply]⟩
  let φ {Y Z : FDComod ℂ (OqSL ℂ q (n + 1)).1} (f : Y ⟶ Z) :
      ((toRep q n).obj Y).V →ₗ[A] ((toRep q n).obj Z).V :=
    { FDComod.Hom.toLinearMap f with
      map_smul' := fun a v => Hopf.IsRepHom.apply ((toRep q n).map f).2 a v }
  let Q (Y : FDComod ℂ (OqSL ℂ q (n + 1)).1) : Prop :=
    ∃ (m : ℕ) (F : Fin (m + 1) → FDComod ℂ (OqSL ℂ q (n + 1)).1),
      Subsingleton (F 0) ∧ Nonempty (F (Fin.last m) ≅ Y) ∧
        ∀ k : Fin m, ∃ (W : FDComod ℂ (OqSL ℂ q (n + 1)).1) (f : F k.castSucc ⟶ F k.succ)
          (g : F k.succ ⟶ W), P W ∧ Function.Injective (FDComod.Hom.toLinearMap f) ∧
            Function.Exact (FDComod.Hom.toLinearMap f) (FDComod.Hom.toLinearMap g) ∧
            Function.Surjective (FDComod.Hom.toLinearMap g)
  let D (x : {x : Fin n → ℤ // (CartanDatum.typeA n).IsDominant x}) : ModuleCat A :=
    WeylModule (CartanDatum.typeA n) ℂ q x.1
  change Q X ↔ HasFiltration A (fun x => D x) ((toRep q n).obj X).V
  constructor
  · rintro ⟨m, F, h0, ⟨e⟩, hF⟩
    have h (k) : HasFiltration A (fun x => D x) ((toRep q n).obj (F k)).V := by
      induction k using Fin.induction with
      | zero =>
        have : Subsingleton ((toRep q n).obj (F 0)).V := h0
        exact hasFiltration_of_subsingleton _
      | succ k ih =>
        obtain ⟨W, f, g, hW, hf, hfg, hg⟩ := hF k
        obtain ⟨x, hx, e, he⟩ := (hP W).1 hW
        exact HasFiltration.of_exact (φ f) (φ g) hf hg hfg ih
          ((hasFiltration_apply (fun x => D x) ⟨x, hx⟩).of_linearEquiv (he.toLinearEquiv e))
    exact (h (Fin.last m)).of_linearEquiv ((Hopf.FDRep.isRepHom_linearEquivOfIso
      ((toRep q n).mapIso e)).toLinearEquiv (Hopf.FDRep.linearEquivOfIso ((toRep q n).mapIso e)))
  · intro h
    refine h.submodule_induction (P := fun N => ∀ Y (j : Y ⟶ X),
      Function.Injective (φ j) → LinearMap.range (φ j) = N → Q Y)
      (fun Y j hj hr => ?_) (fun N N' hle i s hs hNs ih Y j hj hr => ?_) X (𝟙 X)
      Function.injective_id LinearMap.range_id
    · have h0 (v) : φ j v = 0 := (Submodule.mem_bot A).1 (hr.le ⟨v, rfl⟩)
      exact ⟨0, fun _ => Y, ⟨fun v w => hj ((h0 v).trans (h0 w).symm)⟩, ⟨Iso.refl Y⟩,
        fun k => k.elim0⟩
    · -- the Weyl module `D i` is a quotient `g : Y ⟶ Z`, and the kernel `K` of `g` has image `N`
      let j' : ((toRep q n).obj Y).V →ₗ[A] N' := (φ j).codRestrict N' fun v => hr.le ⟨v, rfl⟩
      have hj' : Function.Surjective (s ∘ₗ j') := hs.comp fun ⟨x, hx⟩ => by
        obtain ⟨v, rfl⟩ := hr.ge hx
        exact ⟨v, rfl⟩
      obtain ⟨Z, g, e, he, hge⟩ := exists_toRep_of_surjective (X := Y)
        (σ := WeylModule.action (CartanDatum.typeA n) ℂ q i.1)
        (s := (s ∘ₗ j').restrictScalars ℂ)
        (fun a => LinearMap.ext fun v => (s ∘ₗ j').map_smul a v) hj'
      obtain ⟨K, -, f, -, hf, -, hfg, -⟩ := exists_exact Y
        (LinearMap.ker (FDComod.Hom.toLinearMap g)) fun a _ hv => ((φ g).map_smul a _).trans
          ((congrArg (((toRep q n).obj Z).ρ a) hv).trans (map_zero _))
      have hN : LinearMap.range (φ (f ≫ j)) = N := by
        ext x
        constructor
        · rintro ⟨v, rfl⟩
          obtain ⟨y, hy⟩ := (hNs (j' (φ f v))).1 (e.injective
            ((hge _).trans (Eq.trans (hfg.le ⟨v, rfl⟩) (map_zero e).symm)))
          exact Set.mem_of_eq_of_mem (congrArg Subtype.val hy).symm y.2
        · intro hx
          obtain ⟨w, rfl⟩ := hr.ge (hle hx)
          obtain ⟨v, rfl⟩ := hfg.ge ((hge w).symm.trans
            ((congrArg e ((hNs (j' w)).2 ⟨⟨_, hx⟩, rfl⟩)).trans (map_zero e)))
          exact ⟨v, rfl⟩
      obtain ⟨m, F, h0, ⟨e0⟩, hF⟩ := ih K (f ≫ j) (hj.comp hf) hN
      refine ⟨m + 1, Fin.snoc (α := fun _ => FDComod ℂ (OqSL ℂ q (n + 1)).1) F Y, ?_, ?_,
        fun k => ?_⟩
      · rwa [← Fin.castSucc_zero, Fin.snoc_castSucc]
      · rw [Fin.snoc_last]
        exact ⟨Iso.refl Y⟩
      · induction k using Fin.lastCases with
        | last =>
          rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
          have he0 := (FDComod.linearEquivOfIso e0).bijective
          refine ⟨Z, e0.hom ≫ f, g, (hP Z).2 ⟨i.1, i.2, e, he⟩, hf.comp he0.1,
            fun y => ⟨fun hy => ?_, ?_⟩, fun z => ?_⟩
          · obtain ⟨v, rfl⟩ := hfg.ge hy
            obtain ⟨w, rfl⟩ := he0.2 v
            exact ⟨w, rfl⟩
          · rintro ⟨w, rfl⟩
            exact hfg.le ⟨_, rfl⟩
          · obtain ⟨v, hv⟩ := hj' (e.symm z)
            exact ⟨v, (hge v).symm.trans ((congrArg e hv).trans (e.apply_symm_apply z))⟩
        | cast k =>
          rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hF k

/-- A monoidal functor sends an exact pairing to an exact pairing. -/
private abbrev exactPairingObj {C D : Type*} [Category C] [Category D] [MonoidalCategory C]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (X Y : C) [ExactPairing X Y] :
    ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' := Functor.LaxMonoidal.ε F ≫ F.map (ExactPairing.coevaluation X Y) ≫
    Functor.OplaxMonoidal.δ F X Y
  evaluation' := Functor.LaxMonoidal.μ F Y X ≫ F.map (ExactPairing.evaluation X Y) ≫
    Functor.OplaxMonoidal.η F
  coevaluation_evaluation' := by
    have h1 : Functor.OplaxMonoidal.η F ▷ F.obj Y ≫ Functor.LaxMonoidal.ε F ▷ F.obj Y = 𝟙 _ := by
      rw [← MonoidalCategory.comp_whiskerRight, Functor.Monoidal.η_ε,
        MonoidalCategory.id_whiskerRight]
    have h2 : F.obj Y ◁ Functor.OplaxMonoidal.δ F X Y ≫ F.obj Y ◁ Functor.LaxMonoidal.μ F X Y =
        𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.δ_μ,
        MonoidalCategory.whiskerLeft_id]
    have h3 : F.map (Y ◁ ExactPairing.coevaluation X Y) ≫ F.map (α_ Y X Y).inv ≫
        F.map (ExactPairing.evaluation X Y ▷ Y) = F.map (ρ_ Y).hom ≫ F.map (λ_ Y).inv := by
      rw [← F.map_comp, ← F.map_comp, ← F.map_comp, ExactPairing.coevaluation_evaluation]
    rw [← cancel_mono (λ_ (F.obj Y)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
    rw [Functor.LaxMonoidal.left_unitality, Functor.LaxMonoidal.right_unitality,
      reassoc_of% h1, Functor.LaxMonoidal.μ_natural_left_assoc,
      ← Functor.LaxMonoidal.associativity_inv_assoc, reassoc_of% h2,
      Functor.LaxMonoidal.μ_natural_right_assoc, reassoc_of% h3,
      ← F.map_comp (λ_ Y).inv, Iso.inv_hom_id, F.map_id, Category.comp_id]
  evaluation_coevaluation' := by
    have h1 : F.obj X ◁ Functor.OplaxMonoidal.η F ≫ F.obj X ◁ Functor.LaxMonoidal.ε F = 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.η_ε,
        MonoidalCategory.whiskerLeft_id]
    have h2 : Functor.OplaxMonoidal.δ F X Y ▷ F.obj X ≫ Functor.LaxMonoidal.μ F X Y ▷ F.obj X =
        𝟙 _ := by
      rw [← MonoidalCategory.comp_whiskerRight, Functor.Monoidal.δ_μ,
        MonoidalCategory.id_whiskerRight]
    have h3 : F.map (ExactPairing.coevaluation X Y ▷ X) ≫ F.map (α_ X Y X).hom ≫
        F.map (X ◁ ExactPairing.evaluation X Y) = F.map (λ_ X).hom ≫ F.map (ρ_ X).inv := by
      rw [← F.map_comp, ← F.map_comp, ← F.map_comp, ExactPairing.evaluation_coevaluation]
    rw [← cancel_mono (ρ_ (F.obj X)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
    rw [Functor.LaxMonoidal.right_unitality, Functor.LaxMonoidal.left_unitality,
      reassoc_of% h1, Functor.LaxMonoidal.μ_natural_right_assoc,
      ← Functor.LaxMonoidal.associativity_assoc, reassoc_of% h2,
      Functor.LaxMonoidal.μ_natural_left_assoc, reassoc_of% h3,
      ← F.map_comp (ρ_ X).inv, Iso.inv_hom_id, F.map_id, Category.comp_id]

/-- **Tilting modules.**  The representation of a comodule is a tilting module exactly when it and
the representation of the dual comodule have Weyl filtrations. -/
theorem isTilting_toRep_iff (X D : FDComod ℂ (OqSL ℂ q (n + 1)).1) [ExactPairing X D] :
    isTilting (CartanDatum.typeA n) q ((toRep q n).obj X) ↔
      (letI : Module (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ q)
          ((toRep q n).obj X).V := Module.compHom _ ((toRep q n).obj X).ρ.toRingHom;
        HasWeylFiltration (CartanDatum.typeA n) ℂ q ((toRep q n).obj X).V) ∧
      (letI : Module (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ q)
          ((toRep q n).obj D).V := Module.compHom _ ((toRep q n).obj D).ρ.toRingHom;
        HasWeylFiltration (CartanDatum.typeA n) ℂ q ((toRep q n).obj D).V) := by
  have p : ExactPairing ((toRep q n).obj X) ((toRep q n).obj D) :=
    exactPairingObj (toRep q n) X D
  let e : (toRep q n).obj D ≅ ((toRep q n).obj X)ᘁ := rightDualIso p inferInstance
  let A := RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ q
  let _ (M : Hopf.FDRep ℂ A) : Module A M.V := Module.compHom M.V M.ρ.toRingHom
  have h : HasWeylFiltration (CartanDatum.typeA n) ℂ q (((toRep q n).obj X)ᘁ : Hopf.FDRep ℂ A).V ↔
      HasWeylFiltration (CartanDatum.typeA n) ℂ q ((toRep q n).obj D).V :=
    ⟨HasFiltration.of_linearEquiv (Hopf.FDRep.isRepHom_linearEquivOfIso e.symm).toLinearEquiv,
      HasFiltration.of_linearEquiv (Hopf.FDRep.isRepHom_linearEquivOfIso e).toLinearEquiv⟩
  exact (and_iff_right (isTypeOne_toRep X)).trans (and_congr_right fun _ =>
    (hasDualWeylFiltration_iff_hasWeylFiltration_dualRep _ q ((toRep q n).obj X).ρ
      (CartanDatum.isFiniteType_typeA n)).trans h)

end VerlindeSL
