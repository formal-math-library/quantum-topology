/-
Extension of derivations, and smoothness at a point.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Smooth.Locus

/-!
# Smoothness at a point by derivations

Derivations extend along smooth maps. Conversely a map of smooth algebras is smooth at a point if
the derivations to the residue field extend. So a map of smooth families is smooth near the fibre
over a closed part of the base if it is smooth on this fibre.

## Main results

* `Derivation.exists_extension`: derivations extend along smooth maps;
* `Algebra.FormallySmooth.of_exists_derivation`: the converse at a closed point;
* `Algebra.isSmoothAt_of_fibre`: smoothness near a fibre.
-/

open scoped TensorProduct
open KaehlerDifferential IsLocalRing

/-- **Derivations extend along formally smooth maps.** -/
theorem Derivation.exists_extension {k A B M : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.FormallySmooth A B]
    [AddCommGroup M] [Module k M] [Module A M] [Module B M] [IsScalarTower k A M]
    [IsScalarTower k B M] [IsScalarTower A B M] (d : Derivation k A M) :
    ∃ d' : Derivation k B M, ∀ a, d' (algebraMap A B a) = d a := by
  have hg : Function.Injective (mapBaseChange k A B) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k A B x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (KaehlerDifferential.map k A B B)
    LinearMap.id (KaehlerDifferential.map_surjective k A B)
  obtain ⟨-, l, hl⟩ := ((exact_mapBaseChange_map k A B).split_tfae'.out 0 1 rfl rfl).1 ⟨hg, s, hs⟩
  refine ⟨(d.liftKaehlerDifferential.liftBaseChange B ∘ₗ l).compDer (D k B), fun a => ?_⟩
  have hl' : l (D k B (algebraMap A B a)) = 1 ⊗ₜ D k A a := by
    simpa using DFunLike.congr_fun hl (1 ⊗ₜ D k A a)
  simp [hl']

/-- A derivation that vanishes on the kernel of a surjection descends. -/
theorem Derivation.exists_descent {k A A₀ M : Type*} [CommRing k] [CommRing A] [CommRing A₀]
    [Algebra k A] [Algebra k A₀] [Algebra A A₀] [IsScalarTower k A A₀] [AddCommGroup M] [Module k M]
    [Module A M] [Module A₀ M] [IsScalarTower A A₀ M] (hA : Function.Surjective (algebraMap A A₀))
    (d : Derivation k A M) (hd : ∀ a, algebraMap A A₀ a = 0 → d a = 0) :
    ∃ d₀ : Derivation k A₀ M, ∀ a, d₀ (algebraMap A A₀ a) = d a := by
  have hd' {a b : A} (h : algebraMap A A₀ a = algebraMap A A₀ b) : d a = d b :=
    sub_eq_zero.1 ((map_sub d a b).symm.trans (hd _ ((map_sub _ _ _).trans (sub_eq_zero.2 h))))
  let s := Function.surjInv hA
  have hs (x : A₀) : algebraMap A A₀ (s x) = x := Function.surjInv_eq hA x
  let l : A₀ →ₗ[k] M :=
    { toFun := fun x => d (s x)
      map_add' := fun x y => (hd' (by simp [hs])).trans (map_add d (s x) (s y))
      map_smul' := fun c x => (hd' (by simp [hs, Algebra.smul_def,
        ← IsScalarTower.algebraMap_apply])).trans (map_smul d c (s x)) }
  refine ⟨Derivation.mk' l fun x y => ?_, fun a => hd' (hs _)⟩
  refine (hd' (b := s x * s y) (by simp [hs])).trans ((d.leibniz _ _).trans ?_)
  rw [← algebraMap_smul A₀ (s x), ← algebraMap_smul A₀ (s y), hs, hs]
  rfl

namespace Algebra

section Local

variable {k A S : Type*} [CommRing k] [CommRing A] [CommRing S] [Algebra k A] [Algebra k S]
  [Algebra A S] [IsScalarTower k A S] [IsLocalRing S]

/-- A map of differentials is injective at the closed point if derivations extend. -/
theorem injective_lTensor_mapBaseChange_of_exists_derivation
    (h : ∀ d : Derivation k A (ResidueField S), ∃ d' : Derivation k S (ResidueField S),
      ∀ a, d' (algebraMap A S a) = d a) :
    Function.Injective ((mapBaseChange k A S).lTensor (ResidueField S)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  refine (Module.forall_dual_apply_eq_zero_iff (ResidueField S) x).1 fun φ => ?_
  let f : Ω[A⁄k] →ₗ[A] ResidueField S :=
    ((φ.restrictScalars S ∘ₗ TensorProduct.mk S (ResidueField S) (S ⊗[A] Ω[A⁄k]) 1).restrictScalars
      A) ∘ₗ TensorProduct.mk A S Ω[A⁄k] 1
  obtain ⟨d, hd⟩ := h (f.compDer (D k A))
  have key : φ = d.liftKaehlerDifferential.liftBaseChange (ResidueField S) ∘ₗ
      (mapBaseChange k A S).baseChange (ResidueField S) := by
    ext a
    simpa [f] using (hd a).symm
  rw [key, LinearMap.comp_apply, LinearMap.baseChange_eq_ltensor, hx, map_zero]

/-- **A map of smooth algebras is smooth at a closed point at which derivations extend.** -/
theorem FormallySmooth.of_exists_derivation [FormallySmooth k A] [EssFiniteType k A]
    [FormallySmooth k S] [EssFiniteType k S]
    (h : ∀ d : Derivation k A (ResidueField S), ∃ d' : Derivation k S (ResidueField S),
      ∀ a, d' (algebraMap A S a) = d a) : FormallySmooth A S := by
  have : Module.Free S Ω[S⁄k] := Module.free_of_flat_of_isLocalRing
  obtain ⟨l, hl⟩ := (split_injective_iff_lTensor_residueField_injective _).2
    (injective_lTensor_mapBaseChange_of_exists_derivation h)
  have hm : Function.Injective (mapBaseChange k A S) :=
    Function.LeftInverse.injective (g := l) fun x => DFunLike.congr_fun hl x
  refine ⟨?_, ⟨fun x y => ?_⟩⟩
  · obtain ⟨-, i, hi⟩ := ((exact_mapBaseChange_map k A S).split_tfae'.out 1 0 rfl rfl).1
      ⟨map_surjective k A S, l, hl⟩
    exact .of_split i _ hi
  · have h₀ : H1Cotangent.δ k A S = 0 := LinearMap.ext fun x =>
      hm (((H1Cotangent.exact_δ_mapBaseChange k A S).apply_apply_eq_zero x).trans (map_zero _).symm)
    obtain ⟨x, rfl⟩ := (H1Cotangent.exact_map_δ k A S x).1 (DFunLike.congr_fun h₀ x)
    obtain ⟨y, rfl⟩ := (H1Cotangent.exact_map_δ k A S y).1 (DFunLike.congr_fun h₀ y)
    exact congrArg _ (Subsingleton.elim x y)

end Local

/-- **A map of smooth families is smooth at the points over a closed part of the base over which
it is smooth.** -/
theorem isSmoothAt_of_fibre {k A A₀ B B₀ : Type*} [CommRing k] [CommRing A] [CommRing A₀]
    [CommRing B] [CommRing B₀] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra A A₀] [Algebra A₀ B₀] [Algebra B B₀] [Smooth k A] [Smooth k B] [FormallySmooth A₀ B₀]
    (h : (algebraMap A₀ B₀).comp (algebraMap A A₀) = (algebraMap B B₀).comp (algebraMap A B))
    (hA : Function.Surjective (algebraMap A A₀)) (hB : Function.Surjective (algebraMap B B₀))
    {I : Ideal k} (hI : RingHom.ker (algebraMap A A₀) = I.map (algebraMap k A)) (q : Ideal B₀)
    [q.IsPrime] : IsSmoothAt A (q.comap (algebraMap B B₀)) := by
  let T := Localization.AtPrime (q.comap (algebraMap B B₀))
  let ρ : B₀ →+* ResidueField T := RingHom.liftOfSurjective (algebraMap B B₀) hB
    ⟨algebraMap B (ResidueField T), fun b hb => by
      rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply B T (ResidueField T),
        ResidueField.algebraMap_eq, residue_eq_zero_iff]
      refine (IsLocalization.AtPrime.to_map_mem_maximal_iff T (q.comap (algebraMap B B₀)) b).2 ?_
      exact Ideal.mem_comap.2 ((RingHom.mem_ker.1 hb).symm ▸ q.zero_mem)⟩
  have hρ (b : B) : ρ (algebraMap B B₀ b) = algebraMap B (ResidueField T) b :=
    RingHom.liftOfSurjective_comp_apply _ _ _ _
  let _ : Algebra B₀ (ResidueField T) := ρ.toAlgebra
  let _ : Algebra A₀ (ResidueField T) := (ρ.comp (algebraMap A₀ B₀)).toAlgebra
  let _ : Algebra k A₀ := ((algebraMap A A₀).comp (algebraMap k A)).toAlgebra
  let _ : Algebra k B₀ := ((algebraMap B B₀).comp (algebraMap k B)).toAlgebra
  have : IsScalarTower k A A₀ := .of_algebraMap_eq' rfl
  have : IsScalarTower k B B₀ := .of_algebraMap_eq' rfl
  have : IsScalarTower A₀ B₀ (ResidueField T) := .of_algebraMap_eq' rfl
  have : IsScalarTower B B₀ (ResidueField T) := .of_algebraMap_eq fun b => (hρ b).symm
  have : IsScalarTower A A₀ (ResidueField T) := .of_algebraMap_eq fun a =>
    ((congrArg ρ (DFunLike.congr_fun h a)).trans ((hρ _).trans
      (IsScalarTower.algebraMap_apply A B (ResidueField T) a).symm)).symm
  have : IsScalarTower k A₀ B₀ := .of_algebraMap_eq fun c =>
    ((DFunLike.congr_fun h (algebraMap k A c)).trans (congrArg (algebraMap B B₀)
      (IsScalarTower.algebraMap_apply k A B c).symm)).symm
  have : IsScalarTower k B₀ (ResidueField T) := .to₁₃₄ k B B₀ (ResidueField T)
  have : IsScalarTower k A₀ (ResidueField T) := .to₁₂₄ k A₀ B₀ (ResidueField T)
  refine FormallySmooth.of_exists_derivation (k := k) fun d => ?_
  have hd (a : A) (ha : algebraMap A A₀ a = 0) : d a = 0 := by
    have ha' := hI.le (RingHom.mem_ker.2 ha)
    clear ha
    induction ha' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, -, rfl⟩ := hx
      exact d.map_algebraMap c
    | zero => exact map_zero d
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x hx hdx =>
      rw [smul_eq_mul, d.leibniz, hdx, smul_zero, zero_add, ← algebraMap_smul A₀ x,
        RingHom.mem_ker.1 (hI.ge hx), zero_smul]
  obtain ⟨d₀, hd₀⟩ := d.exists_descent hA hd
  obtain ⟨d₁, hd₁⟩ := d₀.exists_extension (B := B₀)
  obtain ⟨d₂, hd₂⟩ := (d₁.compAlgebraMap B).exists_extension (B := T)
  refine ⟨d₂, fun a => ?_⟩
  rw [IsScalarTower.algebraMap_apply A B T, hd₂]
  exact (congrArg d₁ (DFunLike.congr_fun h a).symm).trans ((hd₁ _).trans (hd₀ a))

end Algebra
