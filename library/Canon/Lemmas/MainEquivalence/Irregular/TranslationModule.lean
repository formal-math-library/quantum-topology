/-
Modules over the functions on a group and operators on a base.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GoodFiltration
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.MainEquivalence.Frame.Coefficients
import Canon.Lemmas.MainEquivalence.Irregular.HighestFunctions

/-!
# Modules over functions on a group and operators on a base

Let `D` be a ring with a differential frame.  On a module over the functions on a group and `D` let
the operators of the root datum act along the right translations of functions.  Then the whole Lie
algebra acts, and a finitely generated module has no torsion over the functions on the group.

## Main definition

* `HopfAlgebra.TriangularFrame.IsTranslationModule`

## Main results

* `HopfAlgebra.TriangularFrame.IsTranslationModule.exists_action`: the Lie algebra.
* `HopfAlgebra.TriangularFrame.IsTranslationModule.eq_zero_of_smul_eq_zero`: no torsion.
-/

noncomputable section

open scoped TensorProduct
open RootPairing

universe u

/-- An algebra of finite type with coefficients in a noetherian algebra. -/
theorem Algebra.FiniteType.isNoetherianRing_tensorProduct (k A R : Type*) [CommRing k] [CommRing A]
    [CommRing R] [Algebra k A] [Algebra k R] [Algebra.FiniteType k A] [IsNoetherianRing R] :
    IsNoetherianRing (A ⊗[k] R) :=
  have := Algebra.FiniteType.isNoetherianRing R (R ⊗[k] A)
  isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm k R A).toRingEquiv

namespace RootPairing.Base.WeightRep

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {k : Type*}
  [Field k] {b : P.Base} {V : Type*} [AddCommGroup V] [Module k V] (ρ : WeightRep k b V)

/-- An additive map on the weights acts on a representation. -/
theorem exists_torusAction (l : X → k) :
    ∃ t : Module.End k V, ∀ μ, ∀ x ∈ ρ.wt μ, t x = l μ • x := by
  classical
  refine ⟨DirectSum.toModule k X V (fun μ => l μ • (ρ.wt μ).subtype) ∘ₗ ρ.decomposeWt.toLinearMap,
    fun μ x hx => ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ρ.decomposeWt_of_mem hx]
  exact (DirectSum.toModule_lof k μ _).trans rfl

end RootPairing.Base.WeightRep

namespace HopfAlgebra.TriangularFrame

open PointDerivation (leftInvariant leftInvariant_lie leftInvariant_smul_add)

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X ι Y : Type*} [AddCommGroup X] [Module.Free ℤ X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : P.Base} (F : TriangularFrame φ b)

/-- A module over the functions on the group and over a ring `D`, on which the operators of the root
datum act by derivations along the right translations of functions and the Borel subgroup acts. -/
structure IsTranslationModule (D : Type*) [Ring D] [Algebra k D] {M : Type*} [AddCommGroup M]
    [Module k M] [Module (H ⊗[k] D) M] (ρ : Base.WeightRep k b M) : Prop where
  e_smul (i) (a : H) (d : D) m : ρ.e i ((a ⊗ₜ[k] d) • m) =
    (F.functionRep.e i a ⊗ₜ[k] d) • m + (a ⊗ₜ[k] d) • ρ.e i m
  f_smul (i) (a : H) (d : D) m : ρ.f i ((a ⊗ₜ[k] d) • m) =
    (F.functionRep.f i a ⊗ₜ[k] d) • m + (a ⊗ₜ[k] d) • ρ.f i m
  smul_mem {χ ψ} {a : H} (d : D) {m} : a ∈ F.functionRep.wt χ → m ∈ ρ.wt ψ →
    (a ⊗ₜ[k] d) • m ∈ ρ.wt (χ + ψ)
  nilpotent m : ∃ N : ℕ, ∀ w : List b.support, N ≤ w.length → (w.map ρ.e).prod m = 0

variable {R D M : Type*} [CommRing R] [Algebra k R] [Ring D] [Algebra k D] {n : ℕ}
  (Φ : DifferentialFrame R D n) (hΦ : ∀ a, Φ.coeff (algebraMap k R a) = algebraMap k D a)
  [AddCommGroup M] [Module k M] [Module (H ⊗[k] D) M] [IsScalarTower k (H ⊗[k] D) M]
  {ρ : Base.WeightRep k b M}

namespace IsTranslationModule

variable {F} (h : F.IsTranslationModule D ρ)

include h in
/-- Each member of the Lie algebra acts on the module along its translations of functions. -/
theorem exists_action (ξ : PointDerivation k H) : ∃ t : M →ₗ[k] M, ∀ (a : H) m,
    t ((a ⊗ₜ[k] (1 : D)) • m) =
      (leftInvariant ξ a ⊗ₜ[k] (1 : D)) • m + (a ⊗ₜ[k] (1 : D)) • t m := by
  have hs (c : k) (x : H ⊗[k] D) (m : M) : x • c • m = c • x • m := by
    rw [← algebraMap_smul (H ⊗[k] D) c m, ← algebraMap_smul (H ⊗[k] D) c (x • m), smul_smul,
      smul_smul, Algebra.commutes]
  induction ξ using F.induction with
  | ht l =>
    obtain ⟨t, ht⟩ := ρ.exists_torusAction l
    refine ⟨t, fun a m => ?_⟩
    have ha : a ∈ ⨆ χ, F.functionRep.wt χ := F.functionRep.iSup_wt ▸ Submodule.mem_top
    have hm : m ∈ ⨆ ψ, ρ.wt ψ := ρ.iSup_wt ▸ Submodule.mem_top
    induction ha using Submodule.iSup_induction' with
    | mem χ a ha =>
      induction hm using Submodule.iSup_induction' with
      | mem ψ m hm =>
        rw [ht _ _ (h.smul_mem 1 ha hm), ht _ _ hm, mem_functionWeight.1 ha l, hs, map_add,
          add_smul, ← TensorProduct.smul_tmul', smul_assoc]
      | zero => simp only [smul_zero, map_zero, add_zero]
      | add m m' _ _ hm hm' => simp only [smul_add, map_add, hm, hm', add_add_add_comm]
    | zero => simp only [TensorProduct.zero_tmul, zero_smul, map_zero, add_zero]
    | add a a' _ _ ha ha' =>
      simp only [TensorProduct.add_tmul, add_smul, map_add, ha, ha', add_add_add_comm]
  | he i => exact ⟨ρ.e i, fun a m => h.e_smul i a 1 m⟩
  | hf i => exact ⟨ρ.f i, fun a m => h.f_smul i a 1 m⟩
  | h0 => exact ⟨0, fun a m => by simp [PointDerivation.leftInvariant_apply]⟩
  | hadd x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s + t, fun a m => ?_⟩
    have := leftInvariant_smul_add 1 x y a
    rw [one_smul, one_smul] at this
    rw [this, TensorProduct.add_tmul, add_smul, LinearMap.add_apply, LinearMap.add_apply, smul_add,
      hs, ht, add_add_add_comm]
  | hsmul c x hx =>
    obtain ⟨s, hs'⟩ := hx
    refine ⟨c • s, fun a m => ?_⟩
    have h0 : leftInvariant (0 : PointDerivation k H) a = 0 := by
      simp [PointDerivation.leftInvariant_apply]
    have := leftInvariant_smul_add c x 0 a
    rw [add_zero, h0, add_zero] at this
    rw [this, LinearMap.smul_apply, hs', LinearMap.smul_apply, hs, smul_add,
      ← TensorProduct.smul_tmul', smul_assoc]
  | hlie x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∘ₗ t - t ∘ₗ s, fun a m => ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, hs, ht, map_add, leftInvariant_lie,
      TensorProduct.sub_tmul, sub_smul, smul_sub]
    abel

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsNoetherianRing R] [Module.Finite (H ⊗[k] D) M]

include h Φ hΦ

/-- **A module of translations has no torsion** over the functions on the group. -/
theorem eq_zero_of_smul_eq_zero {a : H} (ha : a ≠ 0) {m : M} (hm : (a ⊗ₜ[k] (1 : D)) • m = 0) :
    m = 0 := by
  have : IsDomain H := isDomain_of_connectedSpace k H
  have := Algebra.FiniteType.isNoetherianRing_tensorProduct k H R
  have : IsNoetherian (H ⊗[k] D) M := (Φ.withCoefficients hΦ H).isNoetherian_of_finite M
  have hc (a : H) (x : H ⊗[k] D) (m : M) :
      (a ⊗ₜ[k] (1 : D)) • x • m = x • (a ⊗ₜ[k] (1 : D)) • m := by
    rw [smul_smul, smul_smul]
    congr 1
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b d => simp [mul_comm]
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  let T : Submodule (H ⊗[k] D) M :=
    { carrier := {m | ∃ a : H, a ≠ 0 ∧ (a ⊗ₜ[k] (1 : D)) • m = 0}
      zero_mem' := ⟨1, one_ne_zero, smul_zero _⟩
      add_mem' := by
        rintro x y ⟨a, ha, hx⟩ ⟨c, hc', hy⟩
        refine ⟨a * c, mul_ne_zero ha hc', ?_⟩
        have h1 : ((a * c) ⊗ₜ[k] (1 : D)) = (a ⊗ₜ[k] (1 : D)) * (c ⊗ₜ[k] (1 : D)) := by simp
        rw [smul_add, h1, mul_smul, mul_smul, hc a _ x, hx, hy, smul_zero, smul_zero, add_zero]
      smul_mem' := by
        rintro x y ⟨a, ha, hy⟩
        exact ⟨a, ha, by rw [hc, hy, smul_zero]⟩ }
  obtain ⟨c, hc0, hcT⟩ : ∃ c : H, c ≠ 0 ∧ ∀ m ∈ T, (c ⊗ₜ[k] (1 : D)) • m = 0 := by
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian T
    have hT : ∀ m : M, ∃ a : H, a ≠ 0 ∧ (m ∈ T → (a ⊗ₜ[k] (1 : D)) • m = 0) := fun m => by
      by_cases hm : m ∈ T
      · exact hm.imp fun a h => ⟨h.1, fun _ => h.2⟩
      · exact ⟨1, one_ne_zero, fun h => (hm h).elim⟩
    choose a ha haT using hT
    refine ⟨∏ x ∈ s, a x, Finset.prod_ne_zero_iff.2 fun x _ => ha x, fun m hm => ?_⟩
    rw [← hs] at hm
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy⟩ := Finset.dvd_prod_of_mem a hx
      have h1 : ((a x * y) ⊗ₜ[k] (1 : D)) = (y ⊗ₜ[k] (1 : D)) * (a x ⊗ₜ[k] (1 : D)) := by
        simp [mul_comm]
      rw [hy, h1, mul_smul, haT x (hs ▸ Submodule.subset_span hx), smul_zero]
    | zero => exact smul_zero _
    | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
    | smul d x _ hx => rw [hc, hx, smul_zero]
  let I : Ideal H :=
    { carrier := {c | ∀ m ∈ T, (c ⊗ₜ[k] (1 : D)) • m = 0}
      zero_mem' := fun m _ => by rw [TensorProduct.zero_tmul, zero_smul]
      add_mem' := fun {x y} hx hy m hm => by
        rw [TensorProduct.add_tmul, add_smul, hx m hm, hy m hm, add_zero]
      smul_mem' := fun x y hy m hm => by
        have h1 : ((x • y) ⊗ₜ[k] (1 : D)) = (x ⊗ₜ[k] (1 : D)) * (y ⊗ₜ[k] (1 : D)) := by simp
        rw [h1, mul_smul, hy m hm, smul_zero] }
  have hI : I = ⊤ := eq_top_of_forall_leftInvariant (fun e => hc0 ((Submodule.mem_bot H).1
    (e ▸ (hcT : c ∈ I)))) fun ξ x hx m hm => by
      obtain ⟨t, ht⟩ := h.exists_action ξ
      have htm : t m ∈ T := by
        obtain ⟨a, ha, ham⟩ := hm
        refine ⟨a * a, mul_ne_zero ha ha, ?_⟩
        have h1 : ((a * a) ⊗ₜ[k] (1 : D)) = (a ⊗ₜ[k] (1 : D)) * (a ⊗ₜ[k] (1 : D)) := by simp
        have h2 := ht a m
        rw [ham, map_zero] at h2
        have h3 := congrArg ((a ⊗ₜ[k] (1 : D)) • ·) h2
        simp only [smul_zero, smul_add] at h3
        rw [hc a _ m, ham, smul_zero, zero_add] at h3
        rw [h1, mul_smul, ← h3]
      have h2 := ht x m
      rw [hx m hm, hx _ htm, map_zero, add_zero] at h2
      exact h2.symm
  have h1 : (1 : H) ∈ I := hI ▸ Submodule.mem_top
  exact (one_smul (H ⊗[k] D) m).symm.trans (h1 m ⟨a, ha, hm⟩)

end IsTranslationModule

end HopfAlgebra.TriangularFrame
