import Canon.Lemmas.SatakeTheory.Existence.Rigidity.ContractsToSmooth
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.Kaehler.JacobiZariski

/-!
# Derivations and powers of smooth algebras

A derivation extends to a formally smooth algebra, and tuples of points of an algebra that contracts
to a smooth one are the points of such an algebra.

## Main results

* `SatakeTheory.exists_derivation_algebraMap`
* `SatakeTheory.ContractsToSmooth.exists_power`, `SatakeTheory.ContractsToSmooth.exists_pushout`
-/

universe u

open scoped TensorProduct KaehlerDifferential
open CategoryTheory

namespace SatakeTheory

/-- **A derivation extends to a formally smooth algebra.** -/
theorem exists_derivation_algebraMap {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra A B] [Algebra k B] [IsScalarTower k A B] [Algebra.FormallySmooth A B]
    (D : Derivation k A A) :
    ∃ D' : Derivation k B B, ∀ a, D' (algebraMap A B a) = algebraMap A B (D a) := by
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange k A B) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k A B x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  obtain ⟨l, hl⟩ := (((KaehlerDifferential.exact_mapBaseChange_map k A B).split_tfae'.out 0 1 rfl
    rfl).1 ⟨hinj, Module.projective_lifting_property _ LinearMap.id
      (KaehlerDifferential.map_surjective k A B)⟩).2
  let e : B ⊗[A] Ω[A⁄k] →ₗ[B] B := TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton B _ (Algebra.linearMap A B ∘ₗ D.liftKaehlerDifferential))
  refine ⟨(e ∘ₗ l).compDer (KaehlerDifferential.D k B), fun a => ?_⟩
  have h := LinearMap.congr_fun hl (1 ⊗ₜ KaehlerDifferential.D k A a)
  rw [LinearMap.comp_apply, KaehlerDifferential.mapBaseChange_tmul, one_smul,
    KaehlerDifferential.map_D] at h
  change e (l (KaehlerDifferential.D k B (algebraMap A B a))) = _
  rw [h]
  simp [e]

namespace ContractsToSmooth

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- Tuples of points of an algebra that contracts to a smooth one are points of such an algebra. -/
theorem exists_power (hB : ContractsToSmooth A B) (m : ℕ) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C), ContractsToSmooth A C ∧
      ∃ c : Fin m → (B →ₐ[A] C), ∀ (R : Type u) [CommRing R] [Algebra A R]
        (β : Fin m → (B →ₐ[A] R)), ∃! γ : C →ₐ[A] R, ∀ j, γ.comp (c j) = β j := by
  induction m with
  | zero =>
    have : Algebra.Smooth A A := ⟨inferInstance, inferInstance⟩
    exact ⟨A, _, _, of_smooth A, Fin.elim0, fun R _ _ β =>
      ⟨Algebra.ofId A R, fun j => j.elim0, fun γ _ => Subsingleton.elim _ _⟩⟩
  | succ m ih =>
    obtain ⟨C, _, _, hC, c, hc⟩ := ih
    refine ⟨B ⊗[A] C, inferInstance, inferInstance, hB.tensorProduct hC,
      Fin.cons Algebra.TensorProduct.includeLeft
        fun j => Algebra.TensorProduct.includeRight.comp (c j), fun R _ _ β => ?_⟩
    obtain ⟨γ, hγ, hu⟩ := hc R fun j => β j.succ
    refine ⟨Algebra.TensorProduct.productMap (β 0) γ, fun j => ?_, fun δ hδ =>
      Algebra.TensorProduct.ext ?_ ?_⟩
    · refine Fin.cases (Algebra.TensorProduct.productMap_left _ _) (fun j => Eq.trans ?_ (hγ j)) j
      exact AlgHom.ext fun b => Algebra.TensorProduct.productMap_right_apply _ _ _
    · exact (hδ 0).trans (Algebra.TensorProduct.productMap_left _ _).symm
    · exact (hu (δ.comp Algebra.TensorProduct.includeRight) fun j => hδ j.succ).trans
        (Algebra.TensorProduct.productMap_right _ _).symm

/-- Two algebras that contract to smooth ones have a pushout that does. -/
theorem exists_pushout {k A B C : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] [Algebra A B] [IsScalarTower k A B] [CommRing C] [Algebra k C] [Algebra A C]
    [IsScalarTower k A C] (hB : ContractsToSmooth A B) (hC : ContractsToSmooth A C) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra k E) (_ : Algebra A E) (_ : IsScalarTower k A E)
      (b : CommAlgCat.of k B ⟶ CommAlgCat.of k E) (c : CommAlgCat.of k C ⟶ CommAlgCat.of k E),
      ContractsToSmooth A E ∧ IsPushout (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B))
        (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A C)) b c ∧
        CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B) ≫ b =
          CommAlgCat.ofHom (IsScalarTower.toAlgHom k A E) := by
  let b : CommAlgCat.of k B ⟶ CommAlgCat.of k (B ⊗[A] C) :=
    CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let c : CommAlgCat.of k C ⟶ CommAlgCat.of k (B ⊗[A] C) :=
    CommAlgCat.ofHom (Algebra.TensorProduct.includeRight.restrictScalars k)
  have hb : CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B) ≫ b =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (B ⊗[A] C)) := rfl
  have hc : CommAlgCat.ofHom (IsScalarTower.toAlgHom k A C) ≫ c =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (B ⊗[A] C)) :=
    CommAlgCat.hom_ext (AlgHom.ext fun x => Algebra.TensorProduct.includeRight.commutes x)
  have key (R : CommAlgCat.{u} k) (f : CommAlgCat.of k B ⟶ R) (g : CommAlgCat.of k C ⟶ R)
      (w : CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B) ≫ f =
        CommAlgCat.ofHom (IsScalarTower.toAlgHom k A C) ≫ g) : ∃! m, b ≫ m = f ∧ c ≫ m = g := by
    let _ : Algebra A R := (f.hom.toRingHom.comp (algebraMap A B)).toAlgebra
    have : IsScalarTower k A R := .of_algebraMap_eq fun x => (f.hom.commutes x).symm.trans
      (congrArg f.hom (IsScalarTower.algebraMap_apply k A B x))
    let f' : B →ₐ[A] R := { f.hom.toRingHom with commutes' := fun x => rfl }
    let g' : C →ₐ[A] R :=
      { g.hom.toRingHom with commutes' := fun x => (congrArg (fun t => t.hom x) w).symm }
    refine ⟨CommAlgCat.ofHom ((Algebra.TensorProduct.productMap f' g').restrictScalars k),
      ⟨CommAlgCat.hom_ext (AlgHom.ext fun x => Algebra.TensorProduct.productMap_left_apply f' g' x),
        CommAlgCat.hom_ext (AlgHom.ext fun x =>
          Algebra.TensorProduct.productMap_right_apply f' g' x)⟩, fun m ⟨h₁, h₂⟩ => ?_⟩
    let m' : B ⊗[A] C →ₐ[A] R := { m.hom.toRingHom with
      commutes' := fun x => congrArg (fun t => t.hom (algebraMap A B x)) h₁ }
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => AlgHom.congr_fun
      (Algebra.TensorProduct.ext (AlgHom.ext fun y => ?_) (AlgHom.ext fun y => ?_) :
        m' = Algebra.TensorProduct.productMap f' g') x)
    · exact (congrArg (fun t => t.hom y) h₁).trans
        (Algebra.TensorProduct.productMap_left_apply f' g' y).symm
    · exact (congrArg (fun t => t.hom y) h₂).trans
        (Algebra.TensorProduct.productMap_right_apply f' g' y).symm
  exact ⟨B ⊗[A] C, inferInstance, inferInstance, inferInstance, inferInstance, b, c,
    hB.tensorProduct hC, ⟨⟨hb.trans hc.symm⟩, ⟨Limits.PushoutCocone.IsColimit.mk _
      (fun s => (key s.pt s.inl s.inr s.condition).choose)
      (fun s => (key s.pt s.inl s.inr s.condition).choose_spec.1.1)
      (fun s => (key s.pt s.inl s.inr s.condition).choose_spec.1.2)
      fun s m h₁ h₂ => (key s.pt s.inl s.inr s.condition).choose_spec.2 m ⟨h₁, h₂⟩⟩⟩, hb⟩

end ContractsToSmooth

end SatakeTheory
