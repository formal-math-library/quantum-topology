import Canon.DerivedGeometry.DG.FaithfullyFlat
import Canon.Lemmas.DerivedGeometry.SmoothDescent.FiniteSubcover
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Noetherian rings and finite modules along smooth covers

A commutative ring with a family of smooth algebras that cover its spectrum and are Noetherian is
Noetherian, and a module over it is finite when its base changes to the members of such a family
are: a finite subfamily has faithfully flat product.

## Main results

* `RingHom.isNoetherianRing_of_smooth_cover`
* `RingHom.finite_of_smooth_cover`
-/

universe u v

open TensorProduct

namespace RingHom

variable {R : Type u} [CommRing R] {ι : Type v} {S : ι → Type u} [∀ i, CommRing (S i)]
  {f : ∀ i, R →+* S i}

/-- A ring covered by smooth Noetherian algebras is Noetherian. -/
theorem isNoetherianRing_of_smooth_cover (hf : ∀ i, (f i).Smooth)
    (hsurj : ∀ p : PrimeSpectrum R, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (f i)))
    [∀ i, IsNoetherianRing (S i)] : IsNoetherianRing R := by
  let (i : ι) : Algebra R (S i) := (f i).toAlgebra
  have (i : ι) : Algebra.Smooth R (S i) := hf i
  obtain ⟨s, -, hff⟩ := Algebra.exists_finset_smooth_faithfullyFlat_pi hsurj
  exact (isNoetherianRing_iff_ideal_fg R).2 fun I =>
    Ideal.FG.of_FG_map_of_faithfullyFlat (IsNoetherian.noetherian
      (I.map (algebraMap R (∀ i : s, S i))))

/-- A module whose base changes along a smooth cover are finite is finite. -/
theorem finite_of_smooth_cover (hf : ∀ i, (f i).Smooth)
    (hsurj : ∀ p : PrimeSpectrum R, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (f i)))
    {M : Type u} [AddCommGroup M] [Module R M] {N : ι → Type u} [∀ i, AddCommGroup (N i)]
    [∀ i, Module (S i) (N i)] {g : ∀ i, M →ₛₗ[f i] N i}
    (hg : ∀ i, (g i).IsSemilinearBaseChange) [∀ i, Module.Finite (S i) (N i)] :
    Module.Finite R M := by
  classical
  let (i : ι) : Algebra R (S i) := (f i).toAlgebra
  have (i : ι) : Algebra.Smooth R (S i) := hf i
  obtain ⟨s, -, hff⟩ := Algebra.exists_finset_smooth_faithfullyFlat_pi hsurj
  have hfin (i : ι) : Module.Finite (S i) (S i ⊗[R] M) := by
    let := Module.compHom (N i) (f i)
    have : IsScalarTower R (S i) (N i) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    exact Module.Finite.equiv (IsBaseChange.equiv (hg i)).symm
  have hgen (i : ι) : ∃ P : Submodule R M, P.FG ∧
      Subsingleton (S i ⊗[R] (M ⧸ P)) := by
    obtain ⟨G, hG⟩ := (hfin i).fg_top
    obtain ⟨P, hP, hGP⟩ :=
      TensorProduct.exists_finite_submodule_right_of_setFinite (G : Set (S i ⊗[R] M)) G.finite_toSet
    refine ⟨P, Module.Finite.iff_fg.1 hP, subsingleton_of_forall_eq 0 fun y => ?_⟩
    let m : S i ⊗[R] M →ₗ[S i] S i ⊗[R] (M ⧸ P) :=
      AlgebraTensorModule.lTensor (S i) (S i) P.mkQ
    obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective (S i) P.mkQ_surjective y
    change m x = 0
    suffices h : ⊤ ≤ LinearMap.ker m from LinearMap.mem_ker.1 (h Submodule.mem_top)
    rw [← hG, Submodule.span_le]
    intro z hz
    obtain ⟨z', rfl⟩ := hGP hz
    refine LinearMap.mem_ker.2 ?_
    change P.mkQ.lTensor (S i) (P.subtype.lTensor (S i) z') = 0
    rw [← LinearMap.lTensor_comp_apply, show P.mkQ.comp P.subtype = 0 from
      LinearMap.ext fun a => (Submodule.Quotient.mk_eq_zero P).2 a.2, LinearMap.lTensor_zero,
      LinearMap.zero_apply]
  choose P hP hzero using hgen
  let Q : Submodule R M := ⨆ i : s, P i
  have hQ : Q.FG := Submodule.fg_iSup _ fun i => hP i
  have (i : s) : Subsingleton (S i ⊗[R] (M ⧸ Q)) :=
    (LinearMap.lTensor_surjective (S i)
      (Submodule.factor_surjective (le_iSup (fun i : s => P i) i))).subsingleton
  have : Subsingleton ((∀ i : s, S i) ⊗[R] (M ⧸ Q)) :=
    (TensorProduct.piLeft R (M ⧸ Q) fun i : s => S i).toEquiv.subsingleton
  have : Subsingleton (M ⧸ Q) :=
    Module.FaithfullyFlat.lTensor_reflects_triviality R (∀ i : s, S i) (M ⧸ Q)
  rw [Submodule.Quotient.subsingleton_iff] at this
  exact ⟨this ▸ hQ⟩

end RingHom
