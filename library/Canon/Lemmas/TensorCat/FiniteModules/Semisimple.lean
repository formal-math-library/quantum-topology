/-
Finiteness and semisimplicity of the category of finitely generated modules, and the dual
numbers.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Basic
import Canon.Lemmas.TensorCat.SemisimpleCofan
import Canon.TensorCat.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Finite and semisimple categories of finitely generated modules

Over a finite-dimensional algebra `A` over a field `k`, the category `FGModuleCat A` is a
finite `k`-linear abelian category in the sense of `TensorCat.IsFiniteAbelian`
(`isLocallyFinite`, `isFiniteAbelian`), by the facts of
`Canon.Lemmas.TensorCat.FiniteModules.Basic`.

Over a Noetherian ring `R`, an object of `FGModuleCat R` is a direct sum of simple objects
exactly when the module is semisimple, and so the category is semisimple in the
sense of `TensorCat.IsSemisimple` exactly when `R` is a semisimple ring
(`isSemisimple_iff_isSemisimpleRing`).

The dual numbers `k[ε]`, `ε² = 0`, over a field are not a semisimple ring, so their
finitely generated modules form a finite linear abelian category that is not semisimple
(`isFiniteAbelian_dualNumber`, `not_isSemisimple_dualNumber`).
-/

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace TensorCat.FiniteModules

section Finite

/-- Over a Noetherian ring, a module of finite length in the sense of Mathlib is an object
of finite length of the category of finitely generated modules. -/
theorem hasFiniteLength_of_isFiniteLength {R : Type u} [Ring R] [IsNoetherianRing R]
    (X : FGModuleCat.{v} R) (h : IsFiniteLength R X) : HasFiniteLength X :=
  induction_of_isFiniteLength HasFiniteLength.zero HasFiniteLength.step X h

variable (k : Type w) [Field k] (A : Type u) [Ring A] [Algebra k A]

/-- The category of finitely generated modules over a finite-dimensional algebra is a
locally finite linear abelian category. -/
theorem isLocallyFinite [Module.Finite k A] : IsLocallyFinite k (FGModuleCat.{v} A) := by
  have hN : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  exact
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := finite_hom k A
      hasFiniteLength := fun X =>
        hasFiniteLength_of_isFiniteLength X (isFiniteLength_of_fgModuleCat k A X) }

/-- The category of finitely generated modules over a finite-dimensional algebra is a
finite linear abelian category. -/
theorem isFiniteAbelian [Module.Finite k A] [Small.{v} A] :
    IsFiniteAbelian k (FGModuleCat.{v} A) := by
  have hN : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have hA : IsArtinianRing A := IsArtinianRing.of_finite k A
  exact
    { toIsLocallyFinite := isLocallyFinite k A
      enoughProjectives := enoughProjectives
      finite_simples := finite_simples }

end Finite

section Semisimple

variable {R : Type u} [Ring R]

variable [IsNoetherianRing R]

/-- Over a Noetherian ring, a finitely generated module that is a semisimple object of the
category of finitely generated modules is a semisimple module. -/
theorem isSemisimpleModule_of_isSemisimpleObject (X : FGModuleCat.{v} R)
    (h : IsSemisimpleObject X) : IsSemisimpleModule R X := by
  obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := h.exists_cofan
  have hpt : IsSemisimpleModule R c.pt := by
    refine isSemisimpleModule_of_isSemisimpleModule_submodule'
      (p := fun j => LinearMap.range (c.inj j).hom.hom) (fun j => ?_) ?_
    · have hmono : Mono (c.inj j) := by
        have : IsSplitMono (c.inj j) := IsSplitMono.mk' ⟨cofanProj hc j, by simp⟩
        infer_instance
      have hsimple : IsSimpleModule R (S j) := (simple_iff_isSimpleModule _).1 (hS j)
      have := IsSimpleModule.congr
        (LinearEquiv.ofInjective (c.inj j).hom.hom (injective_of_mono (c.inj j))).symm
      infer_instance
    · let N : Submodule R c.pt := ⨆ j, LinearMap.range (c.inj j).hom.hom
      let q : c.pt ⟶ FGModuleCat.of R (c.pt ⧸ N) := FGModuleCat.ofHom N.mkQ
      have hq : q = 0 := Cofan.IsColimit.hom_ext hc _ _ fun j => by
        rw [comp_zero]
        ext x
        exact (Submodule.Quotient.mk_eq_zero N).2
          (Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ x))
      rw [eq_top_iff]
      intro y _
      have hy : N.mkQ y = 0 :=
        congrArg (fun f : c.pt ⟶ FGModuleCat.of R (c.pt ⧸ N) => f.hom.hom y) hq
      exact (Submodule.Quotient.mk_eq_zero N).1 hy
  exact (FGModuleCat.isoToLinearEquiv e).isSemisimpleModule_iff.2 hpt

/-- Over a Noetherian ring, a finitely generated module that is a semisimple module is a
semisimple object of the category of finitely generated modules. -/
theorem isSemisimpleObject_of_isSemisimpleModule (X : FGModuleCat.{v} R)
    [IsSemisimpleModule R X] : IsSemisimpleObject X := by
  classical
  obtain ⟨n, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R X
  have hfin : ∀ i, Module.Finite R (S i) := fun i =>
    Module.Finite.iff_fg.2 (IsNoetherian.noetherian (S i))
  let T : Fin n → FGModuleCat.{v} R := fun i => FGModuleCat.of R (S i)
  let b : Bicone T :=
    { pt := X
      π := fun i => FGModuleCat.ofHom
        ((DFinsupp.lapply (R := R) (M := fun i => S i) i) ∘ₗ e.toLinearMap)
      ι := fun i => FGModuleCat.ofHom
        (e.symm.toLinearMap ∘ₗ (DFinsupp.lsingle (R := R) (M := fun i => S i) i))
      ι_π := fun i j => by
        by_cases hij : i = j
        · subst hij
          rw [dif_pos rfl]
          ext x
          change (e (e.symm (DFinsupp.single i x)) i : X) = x
          rw [LinearEquiv.apply_symm_apply, DFinsupp.single_eq_same]
        · rw [dif_neg hij]
          ext x
          change (e (e.symm (DFinsupp.single i x)) j : X) = (0 : S j)
          rw [LinearEquiv.apply_symm_apply, DFinsupp.single_eq_of_ne (Ne.symm hij)] }
  refine .of_bicone
    ⟨n, T, b, fun i => (simple_iff_isSimpleModule _).2 (hS i), ⟨?_⟩, ⟨Iso.refl _⟩⟩
  refine isBilimitOfTotal b ?_
  ext y
  rw [sum_hom_apply]
  change ∑ j, e.symm (DFinsupp.single j (e y j)) = y
  have hsum : ∑ j, DFinsupp.single j (e y j) = e y := by
    refine DFinsupp.ext fun i => ?_
    rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single i]
    · rw [DFinsupp.single_eq_same]
    · intro j _ hji
      rw [DFinsupp.single_eq_of_ne hji.symm]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [← map_sum, hsum, LinearEquiv.symm_apply_apply]

/-- Over a Noetherian ring, the category of finitely generated modules is semisimple
exactly when the ring is semisimple. -/
theorem isSemisimple_iff_isSemisimpleRing [Small.{v} R] :
    IsSemisimple (FGModuleCat.{v} R) ↔ IsSemisimpleRing R := by
  constructor
  · intro h
    have hfin : Module.Finite R (Shrink.{v} R) := Module.Finite.equiv (Shrink.linearEquiv R R).symm
    have := isSemisimpleModule_of_isSemisimpleObject (FGModuleCat.of R (Shrink.{v} R))
      (h.isSemisimpleObject _)
    exact (Shrink.linearEquiv R R).isSemisimpleModule_iff.1 this
  · intro h
    exact ⟨fun X => isSemisimpleObject_of_isSemisimpleModule X⟩

end Semisimple

section DualNumber

open DualNumber

/-- An element of square zero of a commutative ring annihilates every simple module. -/
theorem smul_eq_zero_of_mul_self_eq_zero {R : Type u} [CommRing R] {r : R} (hr : r * r = 0)
    (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] (s : S) : r • s = 0 := by
  have := IsSimpleModule.nontrivial R S
  rcases LinearMap.bijective_or_eq_zero (LinearMap.lsmul R S r) with h | h
  · exfalso
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    obtain ⟨y, rfl⟩ := h.2 x
    obtain ⟨z, rfl⟩ := h.2 y
    apply hx
    change r • r • z = 0
    rw [← mul_smul, hr, zero_smul]
  · exact LinearMap.congr_fun h s

/-- The algebra of dual numbers `k[ε]`, `ε² = 0`, over a field is not a semisimple ring. -/
theorem not_isSemisimpleRing_dualNumber (k : Type u) [Field k] :
    ¬ IsSemisimpleRing (DualNumber k) := by
  intro h
  have hle : sSup { m : Submodule (DualNumber k) (DualNumber k) | IsSimpleModule (DualNumber k) m } ≤
      LinearMap.ker (LinearMap.lsmul (DualNumber k) (DualNumber k) ε) := by
    refine sSup_le fun m hm x hx => ?_
    have hm' : IsSimpleModule (DualNumber k) m := hm
    have := smul_eq_zero_of_mul_self_eq_zero (eps_mul_eps (R := k)) m ⟨x, hx⟩
    exact congrArg Subtype.val this
  rw [IsSemisimpleModule.sSup_simples_eq_top] at hle
  have h1 : (ε : DualNumber k) • (1 : DualNumber k) = 0 := hle (Submodule.mem_top (x := 1))
  rw [smul_eq_mul, mul_one] at h1
  have h2 := congrArg TrivSqZeroExt.snd h1
  rw [snd_eps, TrivSqZeroExt.snd_zero] at h2
  exact one_ne_zero h2

/-- The dual numbers over a field form a finite-dimensional algebra. -/
theorem finite_dualNumber (k : Type u) [Field k] : Module.Finite k (DualNumber k) :=
  inferInstanceAs (Module.Finite k (k × k))

/-- Finitely generated modules over the dual numbers form a finite linear abelian
category. -/
theorem isFiniteAbelian_dualNumber (k : Type u) [Field k] :
    IsFiniteAbelian k (FGModuleCat.{u} (DualNumber k)) := by
  have hfin := finite_dualNumber k
  exact isFiniteAbelian k (DualNumber k)

/-- The category of finitely generated modules over the dual numbers is not semisimple. -/
theorem not_isSemisimple_dualNumber (k : Type u) [Field k] :
    ¬ IsSemisimple (FGModuleCat.{u} (DualNumber k)) := by
  have hfin := finite_dualNumber k
  have hN : IsNoetherianRing (DualNumber k) := IsNoetherianRing.of_finite k (DualNumber k)
  exact fun h => not_isSemisimpleRing_dualNumber k (isSemisimple_iff_isSemisimpleRing.1 h)

end DualNumber

end TensorCat.FiniteModules
