/-
Functors of CKM type are pivotal and, when full and faithful, equivalences with `Rep(SL_n)`.
-/
import Canon.Lemmas.Hopf.FDRepDual
import Canon.Lemmas.QuantumGroup.ExteriorPowerPivot
import Canon.Lemmas.WebCategory.CKM.Image
import Canon.Skein.Spider.CKMGamma.Equivalence

/-!
# Functors of CKM type are pivotal

* `Skein.CKM.GammaFunctor.exists_dualIso`: the values on cups and caps that define a functor of
  CKM type make it respect the two evaluations of each strand.
* `Skein.CKM.GammaFunctor.isPivotalEquivalence`: a full and faithful one is an equivalence of
  pivotal categories onto `Rep(SL_n)`.
-/

open CategoryTheory MonoidalCategory QuantumGroup TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Skein.CKM.GammaFunctor

variable {K : Type} [Field K] {n : ℕ} {q : Kˣ} [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- A functor of CKM type carries the two caps of a strand to the two evaluations. -/
theorem exists_dualIso (Γ : GammaFunctor n q) (k : Label n) :
    ∃ φ : Γ.functor.obj (Spider.down q k) ≅
      Hopf.FDRep.dual (Γ.functor.obj (Spider.up q k)),
    ∀ (y : (Γ.functor.obj (Spider.down q k)).V) (x : (Γ.functor.obj (Spider.up q k)).V),
      (μ Γ.functor _ _ ≫ Γ.functor.map (Spider.capDown q k) ≫ η Γ.functor).1 (y ⊗ₜ x) =
          contractLeft K _ (φ.hom.1 y ⊗ₜ x) ∧
        (μ Γ.functor _ _ ≫ Γ.functor.map (Spider.capUp q k) ≫ η Γ.functor).1 (x ⊗ₜ y) =
          contractLeft K _ (φ.hom.1 y ⊗ₜ (Γ.functor.obj (Spider.up q k)).ρ
            (Uq.K K q (RootDatum.rootLattice (glCartan n)) (glCartan n).twoRho) x) := by
  let ψ : Hopf.FDRep.dual (exteriorPower n q k.1) ≅
      Hopf.FDRep.dual (Γ.functor.obj (Spider.up q k)) :=
    { hom := rightAdjointMate (Γ.upIso k).hom
      inv := rightAdjointMate (Γ.upIso k).inv
      hom_inv_id := by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
      inv_hom_id := by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id] }
  refine ⟨Γ.downIso k ≪≫ ψ, fun y x => ?_⟩
  have hφ : ∀ v, contractLeft K _ ((Γ.downIso k ≪≫ ψ).hom.1 y ⊗ₜ v) =
      contractLeft K _ ((Γ.downIso k).hom.1 y ⊗ₜ (Γ.upIso k).hom.1 v) := fun v => by
    change contractLeft K _ ((ψ.hom.1 ((Γ.downIso k).hom.1 y)) ⊗ₜ v) = _
    rw [Hopf.FDRep.rightAdjointMate_val]
    rfl
  refine ⟨?_, ?_⟩
  · have h : ((Γ.downIso k).hom ⊗ₘ (Γ.upIso k).hom) ≫
        ε_ (exteriorPower n q k.1) (exteriorPower n q k.1)ᘁ =
        μ Γ.functor _ _ ≫ Γ.functor.map (Spider.capDown q k) ≫ η Γ.functor := by
      rw [← Γ.map_capDown k, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Iso.hom_inv_id,
        id_tensorHom_id, Category.id_comp]
    rw [hφ, ← h]
    rfl
  · have h : ((Γ.upIso k).hom ⊗ₘ (Γ.downIso k).hom) ≫ ((Γ.upIso k).inv ⊗ₘ (Γ.downIso k).inv) ≫
        μ Γ.functor _ _ ≫ Γ.functor.map (Spider.capUp q k) ≫ η Γ.functor =
        μ Γ.functor _ _ ≫ Γ.functor.map (Spider.capUp q k) ≫ η Γ.functor := by
      rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id,
        Category.id_comp]
    rw [hφ, ← h]
    change (((Γ.upIso k).inv ⊗ₘ (Γ.downIso k).inv) ≫ μ Γ.functor _ _ ≫
      Γ.functor.map (Spider.capUp q k) ≫ η Γ.functor).1
        ((Γ.upIso k).hom.1 x ⊗ₜ (Γ.downIso k).hom.1 y) = _
    rw [Γ.map_capUp]
    erw [LinearMap.congr_fun ((Γ.upIso k).hom.2 _) x]
    suffices key : ∀ (w : exteriorPower.Subsets n k.1 →₀ K)
        (f : Module.Dual K (exteriorPower.Subsets n k.1 →₀ K)),
        exteriorPower.pivotPairing q k.1 (w ⊗ₜ f) =
          f (exteriorPower.rep n k.1 q Fact.out
            (Uq.K K q (RootDatum.rootLattice (glCartan n)) (glCartan n).twoRho) w) from
      key ((Γ.upIso k).hom.1 x) ((Γ.downIso k).hom.1 y)
    intro w f
    rw [exteriorPower.pivotPairing, TensorProduct.lift.tmul]
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | single S c =>
      rw [← Finsupp.smul_single_one S c, map_smul, map_smul, map_smul,
        exteriorPower.rep_K_twoRho, Finsupp.linearCombination_single,
        ← Finsupp.smul_single_one S (exteriorPower.pivotValue q k.1 S : K)]
      simp only [map_smul, LinearMap.smul_apply, Module.Dual.eval_apply, smul_eq_mul, one_smul]

/-- A full and faithful functor of CKM type is an equivalence of pivotal categories onto
`Rep(SL_n)`. -/
theorem isPivotalEquivalence (Γ : GammaFunctor n q) (hF : Γ.functor.Full)
    (hf : Γ.functor.Faithful) : IsPivotalEquivalence Γ.functor := by
  have h : ∀ X, repSLn n q (Γ.functor.obj X) := fun X => by
    rw [← Γ.essImage_eq]; exact Γ.functor.obj_mem_essImage X
  refine ⟨⟨h, { essSurj := ⟨fun Y => ?_⟩ }⟩, fun k => Γ.exists_dualIso k⟩
  have hY : Γ.functor.essImage Y.obj := by
    rw [Γ.essImage_eq]; exact Y.property
  exact ⟨hY.witness, ⟨(repSLn n q).isoMk hY.getIso⟩⟩

end Skein.CKM.GammaFunctor
