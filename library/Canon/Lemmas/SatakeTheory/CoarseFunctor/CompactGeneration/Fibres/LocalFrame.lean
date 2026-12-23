import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.ComparisonSequence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.FrameComparison
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.RestrictFactor

/-!
# The comparison map where there is a frame

Let a product of the constant Lie algebra `𝔟` of an algebra `S` and of that of a chart of framed
bundles act on an `S`-algebra `C`.  If the localisation of `C` at a function `h` of `S` is a torsor
of frames over that of `S`, the comparison map is a quasi-isomorphism on forms for the `S`-modules
on which `h` is bijective.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Fibres.FrameLie`: the constants of a chart of framed bundles.
* `SatakeTheory.CoarseFunctor.Fibres.lie_smul_of_isLocalization`: derivations of a localisation.
* `SatakeTheory.CoarseFunctor.Fibres.quasiIso_comparison_of_bijective`
-/

universe u v

open CategoryTheory ClassicalLanglands
open scoped TensorProduct

noncomputable section

attribute [local instance] SatakeTheory.CoarseFunctor.Fibres.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Fibres

attribute [local instance 100] LieRing.ofAssociativeRing

section Localized

variable {S C N : Type*} [CommRing S] [CommRing C] [Algebra S C] [AddCommGroup N] [Module S N]

/-- A module on which a function is bijective is its own localisation. -/
theorem isLocalizedModule_powers_id {h : S} (hN : Function.Bijective fun m : N => h • m) :
    IsLocalizedModule (.powers h) (LinearMap.id : N →ₗ[S] N) where
  map_units := by
    rintro ⟨_, j, rfl⟩
    change IsUnit (algebraMap S (Module.End S N) (h ^ j))
    rw [map_pow]
    exact ((Module.End.isUnit_iff _).2 hN).pow j
  surj m := ⟨(m, 1), one_smul _ m⟩
  exists_of_eq h := ⟨1, congrArg _ h⟩

/-- If a function is bijective on a module, it is so on the base change. -/
theorem bijective_algebraMap_smul {h : S} (hN : Function.Bijective fun m : N => h • m) :
    Function.Bijective fun t : C ⊗[S] N => algebraMap S C h • t := by
  refine (congrArg Function.Bijective (funext fun t => ?_)).mp
    ((LinearEquiv.ofBijective (Algebra.lsmul S S N h) hN).lTensor C).bijective
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => rw [algebraMap_smul]; exact (TensorProduct.smul_tmul h a m).symm
  | add s t hs ht => rw [map_add, hs, ht, smul_add]

/-- A module over a retract `R` of an algebra `C` is contained in its base change to `C`. -/
theorem injective_one_tmul {R : Type*} [CommRing R] [Algebra S R] [Module R N]
    [IsScalarTower S R N] (π : C →ₐ[S] R) : Function.Injective fun m : N => (1 : C) ⊗ₜ[S] m := by
  let ψ : C ⊗[S] N →ₗ[S] N :=
    TensorProduct.lift ((Algebra.lsmul S S N).toLinearMap ∘ₗ π.toLinearMap)
  refine Function.LeftInverse.injective (g := ψ) fun m => ?_
  change π 1 • m = m
  rw [map_one, one_smul]

/-- The Leibniz rule for functions of a localisation that acts on a module. -/
theorem lie_smul_of_isLocalization {k L : Type*} [CommRing k] [LieRing L] [LieRingModule L C]
    [LieRingModule L N] [Module C N] [IsEquivariantModule C L N] {B : Type*} [CommRing B]
    [Algebra k B] [Algebra C B] [Module B N] [IsScalarTower C B N] (P : Submonoid C)
    [IsLocalization P B] {x : L} {D : Derivation k B B}
    (hD : ∀ a, D (algebraMap C B a) = algebraMap C B ⁅x, a⁆) (b : B) (n : N) :
    ⁅x, b • n⁆ = b • ⁅x, n⁆ + D b • n := by
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P b
  set b := IsLocalization.mk' B a s
  have hb : algebraMap C B s * b = algebraMap C B a := IsLocalization.mk'_spec' B a s
  refine ((IsLocalization.map_units B s).smul_left_cancel).1 ?_
  have h := congrArg D hb
  rw [Derivation.leibniz, hD, hD, smul_eq_mul, smul_eq_mul] at h
  have h' := IsEquivariantModule.lie_smul x (s : C) (b • n)
  rw [← algebraMap_smul B (s : C) (b • n), smul_smul, hb, algebraMap_smul,
    IsEquivariantModule.lie_smul, ← algebraMap_smul B ⁅x, a⁆, ← h, ← algebraMap_smul B a, ← hb,
    ← algebraMap_smul B ⁅x, (s : C)⁆, ← algebraMap_smul B (s : C)] at h'
  refine (add_left_cancel (h'.symm.trans ?_) : _ = _)
  module

/-- If the powers of `v` take the functions into a subalgebra, they take the tensors into the
combinations over the subalgebra of tensors with one. -/
theorem exists_pow_smul_mem_closure {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra C B] [Module B (C ⊗[S] N)] [IsScalarTower C B (C ⊗[S] N)] {A : Subalgebra R B} {v : C}
    (hv : algebraMap C B v ∈ A) (hA : ∀ b : B, ∃ j : ℕ, algebraMap C B v ^ j * b ∈ A)
    (t : C ⊗[S] N) : ∃ j : ℕ, v ^ j • t ∈
      AddSubgroup.closure {s | ∃ b ∈ A, ∃ m : N, s = b • (1 : C) ⊗ₜ[S] m} := by
  have hvs (j : ℕ) {t : C ⊗[S] N}
      (ht : t ∈ AddSubgroup.closure {s | ∃ b ∈ A, ∃ m : N, s = b • (1 : C) ⊗ₜ[S] m}) :
      v ^ j • t ∈ AddSubgroup.closure {s | ∃ b ∈ A, ∃ m : N, s = b • (1 : C) ⊗ₜ[S] m} := by
    induction ht using AddSubgroup.closure_induction with
    | mem t ht =>
      obtain ⟨b, hb, m, rfl⟩ := ht
      refine AddSubgroup.subset_closure ⟨algebraMap C B v ^ j * b, mul_mem (pow_mem hv j) hb, m, ?_⟩
      rw [mul_smul, ← map_pow, algebraMap_smul]
    | zero => rw [smul_zero]; exact zero_mem _
    | add s t _ _ hs ht => rw [smul_add]; exact add_mem hs ht
    | neg t _ ht => rw [smul_neg]; exact neg_mem ht
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [smul_zero]; exact zero_mem _⟩
  | tmul a m =>
    obtain ⟨j, hj⟩ := hA (algebraMap C B a)
    refine ⟨j, AddSubgroup.subset_closure ⟨_, hj, m, ?_⟩⟩
    rw [← map_pow, ← map_mul, algebraMap_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      smul_eq_mul, smul_eq_mul, mul_one]
  | add s t hs ht =>
    obtain ⟨i, hi⟩ := hs
    obtain ⟨j, hj⟩ := ht
    refine ⟨i + j, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [add_comm, pow_add, mul_smul]; exact hvs j hi
    · rw [pow_add, mul_smul]; exact hvs i hj

end Localized

/-- The constants of a chart of framed bundles: matrices on the frame, numbers on the generator of
the root and vectors on the coordinates. -/
abbrev FrameLie (k n σ : Type*) : Type _ :=
  (Matrix n n k × k) × (σ → k)

section Frame

open PolynomialExtension

variable {k : Type u} [Field k] [CharZero k] {n σ : Type} [Fintype n] [DecidableEq n] [Fintype σ]
  [DecidableEq σ]

/-- **The comparison map where there is a frame.** Let the constants `𝔟` of an algebra `S` and the
constants of a chart of framed bundles act on an `S`-algebra `C`.  Suppose that the localisation `B`
of `C` at a function `h` of `S` is generated by the entries of an invertible matrix `M`, by a unit
`r` and by coordinates `y j`, after inverting a combination `v` of the coordinates.  Then the
comparison map is a quasi-isomorphism on forms with values in the modules on which `h` is
bijective. -/
theorem quasiIso_comparison_of_bijective {𝔟 : Type v} [LieRing 𝔟] [Module k 𝔟] [Module.Finite k 𝔟]
    [LieRingModule (𝔟 × FrameLie k n σ) k] [LieRinehartRing k (𝔟 × FrameLie k n σ)]
    (hk : ∀ (x : 𝔟 × FrameLie k n σ) (t : k), ⁅x, t⁆ = 0)
    {S C N : Type u} [CommRing S] [Algebra k S] [LieRingModule (𝔟 × FrameLie k n σ) S]
    [CommRing C] [Algebra k C] [Algebra S C] [IsScalarTower k S C]
    [LieRingModule (𝔟 × FrameLie k n σ) C] [IsFlatConnection k (𝔟 × FrameLie k n σ) C]
    [IsEquivariantModule C (𝔟 × FrameLie k n σ) C] [IsEquivariantModule S (𝔟 × FrameLie k n σ) C]
    [AddCommGroup N] [Module k N] [Module S N] [IsScalarTower k S N]
    [LieRingModule (𝔟 × FrameLie k n σ) N] [IsFlatConnection k (𝔟 × FrameLie k n σ) N]
    [IsEquivariantModule S (𝔟 × FrameLie k n σ) N]
    (hN : ∀ (x : FrameLie k n σ) (m : N), ⁅((0, x) : 𝔟 × FrameLie k n σ), m⁆ = 0) {h : S}
    (hh : Function.Bijective fun m : N => h • m) {R B : Type u} [CommRing R] [Algebra S R]
    [IsLocalization.Away h R] [CommRing B] [Algebra k B] [Algebra R B] [Algebra S B] [Algebra C B]
    [IsScalarTower k C B] [IsScalarTower S C B] [IsScalarTower S R B]
    [IsLocalization.Away (algebraMap S C h) B] (π : C →ₐ[S] R) {M : (Matrix n n B)ˣ} {r : Bˣ}
    (hD : ∀ x : FrameLie k n σ, ∃ D : Derivation k B B,
      (∀ a, D (algebraMap C B a) = algebraMap C B ⁅((0, x) : 𝔟 × FrameLie k n σ), a⁆) ∧
        (∀ i j, D (M.1 i j) = ∑ l, x.1.1 l j • M.1 i l) ∧ D r = x.1.2 • (r : B))
    {c : σ → oneCocycles k (𝔟 × FrameLie k n σ) S}
    (hc : ∀ (x : FrameLie k n σ) j, (c j).1 (0, x) = algebraMap k S (x.2 j))
    {y : σ → C} (hy : ∀ (x : 𝔟 × FrameLie k n σ) j, ⁅x, y j⁆ = algebraMap S C ((c j).1 x))
    {f g : σ → B} (hf : ∀ j, f j ∈ Algebra.adjoin R (frameEntries M r))
    (hg : ∀ j, g j ∈ Algebra.adjoin R (frameEntries M r)) (hfg : ∑ j, g j * f j = 1)
    {v : Cˣ} (hv : algebraMap C B v = ∑ j, f j * algebraMap C B (y j))
    (hB : ∀ b : B, ∃ j : ℕ, algebraMap C B v ^ j * b ∈
      Algebra.adjoin R (frameEntries M r ∪ Set.range fun j => algebraMap C B (y j))) :
    QuasiIso
      (formsComparison c y (fun _ : Unit => logCocycle k (𝔟 × FrameLie k n σ) v) N hy) := by
  let _ : LieRingModule (FrameLie k n σ) k := restrictRightModule 𝔟 _ k
  have := lieRinehartRing_restrictRight hk
  let _ : LieRingModule (FrameLie k n σ) S := restrictRightModule 𝔟 _ S
  let _ : LieRingModule (FrameLie k n σ) C := restrictRightModule 𝔟 _ C
  let _ : LieRingModule (FrameLie k n σ) N := restrictRightModule 𝔟 _ N
  have := isFlatConnection_restrictRight hk C
  have := isFlatConnection_restrictRight hk N
  have : IsEquivariantModule C (FrameLie k n σ) C := ⟨fun x => IsEquivariantModule.lie_smul (0, x)⟩
  have : IsEquivariantModule S (FrameLie k n σ) C := ⟨fun x => IsEquivariantModule.lie_smul (0, x)⟩
  have : IsEquivariantModule S (FrameLie k n σ) N := ⟨fun x => IsEquivariantModule.lie_smul (0, x)⟩
  have := isLocalizedModule_powers_id hh
  have := isLocalizedModule_powers_id (bijective_algebraMap_smul (C := C) hh)
  let _ : Module R N := IsLocalizedModule.module (.powers h) (LinearMap.id : N →ₗ[S] N)
  have := IsLocalizedModule.isScalarTower_module (A := R) (.powers h) (LinearMap.id : N →ₗ[S] N)
  let _ : Module B (C ⊗[S] N) := IsLocalizedModule.module (.powers (algebraMap S C h))
    (LinearMap.id : C ⊗[S] N →ₗ[C] C ⊗[S] N)
  have := IsLocalizedModule.isScalarTower_module (A := B) (.powers (algebraMap S C h))
    (LinearMap.id : C ⊗[S] N →ₗ[C] C ⊗[S] N)
  have : IsScalarTower k B (C ⊗[S] N) := .to₁₃₄ k C B _
  have hRN (a : R) (b : C) (m : N) : algebraMap R B a • b ⊗ₜ[S] m = b ⊗ₜ[S] (a • m) := by
    let _ : Module R (C ⊗[S] N) := Module.compHom _ (algebraMap R B)
    have : IsScalarTower S R (C ⊗[S] N) := .of_algebraMap_smul fun s t => by
      change algebraMap R B (algebraMap S R s) • t = s • t
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S C B, algebraMap_smul,
        algebraMap_smul]
    have := IsLocalization.linearMap_compatibleSMul (.powers h) R N (C ⊗[S] N)
    exact (LinearMap.map_smul_of_tower (TensorProduct.mk S C N b) a m).symm
  have hRL (x : FrameLie k n σ) (a : R) (t : C ⊗[S] N) :
      ⁅x, algebraMap R B a • t⁆ = algebraMap R B a • ⁅x, t⁆ := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b m =>
      have h (m : N) : ⁅x, m⁆ = 0 := hN x m
      simp only [hRN, lie_tmul, h, TensorProduct.tmul_zero, add_zero]
    | add s t hs ht => simp only [smul_add, lie_add, hs, ht]
  have hL {x : FrameLie k n σ} {D : Derivation k B B}
      (hD : ∀ a, D (algebraMap C B a) = algebraMap C B ⁅((0, x) : 𝔟 × FrameLie k n σ), a⁆) (b : B)
      (t : C ⊗[S] N) : ⁅x, b • t⁆ = b • ⁅x, t⁆ + D b • t :=
    lie_smul_of_isLocalization (.powers (algebraMap S C h)) hD b t
  have hvB : algebraMap C B v ∈
      Algebra.adjoin R (frameEntries M r ∪ Set.range fun j => algebraMap C B (y j)) := by
    rw [hv]
    exact sum_mem fun j _ => mul_mem (Algebra.adjoin_mono Set.subset_union_left (hf j))
      (Algebra.subset_adjoin (.inr ⟨j, rfl⟩))
  let c' (j : σ) : oneCocycles k (FrameLie k n σ) S :=
    ⟨(c j).1 ∘ₗ LinearMap.inr k 𝔟 _, fun x x' => by
      have h : ((0 : 𝔟), ⁅x, x'⁆) = ⁅((0 : 𝔟), x), ((0 : 𝔟), x')⁆ :=
        Prod.ext (zero_lie 0).symm rfl
      exact (congrArg (c j).1 h).trans ((c j).2 (0, x) (0, x'))⟩
  have hy' (x : FrameLie k n σ) (j : σ) : ⁅x, y j⁆ = algebraMap S C ((c' j).1 x) :=
    hy (0, x) j
  have hM (x : FrameLie k n σ) i j (t : C ⊗[S] N) :
      ⁅x, M.1 i j • t⁆ = M.1 i j • ⁅x, t⁆ + ∑ l, x.1.1 l j • M.1 i l • t := by
    obtain ⟨D, hD, hM, -⟩ := hD x
    rw [hL hD, hM, Finset.sum_smul]
    exact congrArg _ (Finset.sum_congr rfl fun l _ => smul_assoc _ _ _)
  have hr (x : FrameLie k n σ) (t : C ⊗[S] N) :
      ⁅x, (r : B) • t⁆ = (r : B) • ⁅x, t⁆ + x.1.2 • (r : B) • t := by
    obtain ⟨D, hD, -, hr⟩ := hD x
    rw [hL hD, hr, smul_assoc]
  have key := quasiIso_comparison_of_frame (fun x => hk (0, x)) (N := N) hN (injective_one_tmul π)
    (hRN · 1) hRL hM hr (c := c') hc hy' hf hg hfg hv (exists_pow_smul_mem_closure hvB hB)
  let e : PolynomialExtension c' N ≃ₗ[k] PolynomialExtension c N := .refl k ((σ →₀ ℕ) →₀ N)
  let e' : PolynomialExtension (fun _ : Unit => logCocycle k (FrameLie k n σ) v)
      (C ⊗[S] N) ≃ₗ[k] PolynomialExtension (fun _ : Unit =>
        logCocycle k (𝔟 × FrameLie k n σ) v) (C ⊗[S] N) :=
    .refl k ((Unit →₀ ℕ) →₀ C ⊗[S] N)
  refine quasiIso_formsMap_of_restrictRight hk (fun x => hk (0, x)) _ _ ?_ e e'
    (fun x p => ?_) (fun p => ?_) key
  · have : IsAddTorsionFree N := .of_isTorsionFree k N
    refine (injective_constants _ _).comp (value_injective hy' (z := fun j => (0, Pi.single j 1))
      (fun i j => (hc _ i).trans ?_) (fun j => hN _) (injective_one_tmul π))
    change algebraMap k S ((Pi.single j 1 : σ → k) i) = _
    rw [Pi.single_apply, apply_ite (algebraMap k S), map_one, map_zero]
  · rfl
  · rfl

end Frame

end SatakeTheory.CoarseFunctor.Fibres
