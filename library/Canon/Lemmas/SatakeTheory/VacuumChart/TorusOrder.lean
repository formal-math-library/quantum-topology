import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.OrderTorsor
import Canon.Lemmas.SatakeTheory.VacuumChart.Weights
import Mathlib.RingTheory.PicardGroup

/-!
# Torsors of a split torus with given line bundles

Invertible submodules of an algebra, one for each character and multiplicative in it, are the
functions of the weights on a torsor of the split torus. Over a domain each family of invertible
modules, indexed by a basis of the characters, comes from a torsor.

## Main results

* `SatakeTheory.CoarseFunctor.exists_torusTorsor_of_units`: torsors from invertible submodules.
* `SatakeTheory.CoarseFunctor.exists_torusTorsor`: torsors from invertible modules over a domain.
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor IsTorsorOrder cofree legContract orderShear)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k Λ S K : Type u} [Field k] [AddCommGroup Λ] [CommRing S] [Algebra k S] [CommRing K]
  [Algebra k K] [Algebra S K] [IsScalarTower k S K] [FaithfulSMul S K]

/-- The coefficient of the trivial character is a normalised integral. -/
theorem isNormalizedIntegral_characterCoefficient :
    IsNormalizedIntegral (characterCoefficient k (0 : Λ)) where
  map_one := by simp [AddMonoidAlgebra.one_def, characterCoefficient_single]
  contract := rid_lTensor_characterCoefficient 0

/-- Translation of the multiples of a character. -/
theorem cofree_coact_single (c : K) (χ : Λ) :
    (cofree k (AddMonoidAlgebra k Λ) K).coact (c ⊗ₜ AddMonoidAlgebra.single χ 1) =
      (c ⊗ₜ AddMonoidAlgebra.single χ 1) ⊗ₜ AddMonoidAlgebra.single χ 1 := by
  rw [← mul_one c, ← one_mul (AddMonoidAlgebra.single χ (1 : k)),
    ← Algebra.TensorProduct.tmul_mul_tmul,
    (HopfAlgebra.isAlgebraCoaction_cofree k _ K).coact_mul, HopfAlgebra.cofree_coact_tmul_one,
    HopfAlgebra.cofree_coact_one_tmul]
  simp

/-- **A torsor of a split torus** from a system of invertible submodules. -/
theorem exists_torusTorsor_of_units (J : Multiplicative Λ →* (Submodule S K)ˣ) :
    ∃ U : AffineTorsor k (AddMonoidAlgebra k Λ) S,
      ∀ χ, Nonempty ((J (.ofAdd χ) : Submodule S K) ≃ₗ[S] torusWeight U χ) := by
  let l (χ : Λ) : K →ₗ[S] K ⊗[k] AddMonoidAlgebra k Λ :=
    (TensorProduct.AlgebraTensorModule.mk k S K _).flip (AddMonoidAlgebra.single χ 1)
  let N (χ : Λ) : Submodule S (K ⊗[k] AddMonoidAlgebra k Λ) :=
    (J (.ofAdd χ) : Submodule S K).map (l χ)
  have hN (χ ψ : Λ) : N χ * N ψ ≤ N (χ + ψ) := Submodule.mul_le.2 <| by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine ⟨x * y, ?_, ?_⟩
    · rw [ofAdd_add, map_mul, Units.val_mul]
      exact Submodule.mul_mem_mul hx hy
    · simp [l]
  have h1 : (1 : K) ∈ (J (.ofAdd 0) : Submodule S K) := by
    rw [ofAdd_zero, map_one]
    exact Submodule.one_le.1 le_rfl
  let T : Subalgebra S (K ⊗[k] AddMonoidAlgebra k Λ) := (⨆ χ, N χ).toSubalgebra
    (Submodule.mem_iSup_of_mem 0 ⟨1, h1, rfl⟩) fun x y hx hy ↦ by
      induction hx using Submodule.iSup_induction' with
      | zero => rw [zero_mul]; exact zero_mem _
      | add x x' _ _ hx hx' => rw [add_mul]; exact add_mem hx hx'
      | mem χ x hx =>
        induction hy using Submodule.iSup_induction' with
        | zero => rw [mul_zero]; exact zero_mem _
        | add y y' _ _ hy hy' => rw [mul_add]; exact add_mem hy hy'
        | mem ψ y hy =>
          exact Submodule.mem_iSup_of_mem (χ + ψ) (hN χ ψ (Submodule.mul_mem_mul hx hy))
  have hT {χ : Λ} {x : K} (hx : x ∈ (J (.ofAdd χ) : Submodule S K)) :
      x ⊗ₜ AddMonoidAlgebra.single χ 1 ∈ T := Submodule.mem_iSup_of_mem χ ⟨x, hx, rfl⟩
  have hc {t : K ⊗[k] AddMonoidAlgebra k Λ} (ht : t ∈ T) (χ : Λ) :
      legContract (characterCoefficient k χ) t ∈ (J (.ofAdd χ) : Submodule S K) := by
    replace ht : t ∈ ⨆ χ, N χ := ht
    induction ht using Submodule.iSup_induction' with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mem ψ x hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      show legContract _ (x ⊗ₜ AddMonoidAlgebra.single ψ 1) ∈ _
      rw [HopfAlgebra.legContract_tmul, characterCoefficient_single]
      split_ifs with h
      · rwa [one_smul, ← h]
      · rw [zero_smul]; exact zero_mem _
  have hO : IsTorsorOrder T := by
    refine ⟨fun t ht ↦ ?_, fun x hx ↦ ?_, fun h ↦ ?_⟩
    · replace ht : t ∈ ⨆ χ, N χ := ht
      induction ht using Submodule.iSup_induction' with
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | mem ψ x hx =>
        obtain ⟨x, hx, rfl⟩ := hx
        exact ⟨⟨_, hT hx⟩ ⊗ₜ AddMonoidAlgebra.single ψ 1, (cofree_coact_single x ψ).symm⟩
    · have h := hc hx 0
      rw [HopfAlgebra.legContract_tmul, isNormalizedIntegral_characterCoefficient.map_one, one_smul,
        ofAdd_zero, map_one] at h
      exact Submodule.mem_one.1 h
    · induction h using AddMonoidAlgebra.induction_linear with
      | zero => rw [tmul_zero]; exact zero_mem _
      | add x y hx hy => rw [tmul_add]; exact add_mem hx hy
      | single χ r =>
        have key (t : K) (ht : t ∈ (J (.ofAdd (-χ)) * J (.ofAdd χ) : Submodule S K)) :
            (t ⊗ₜ[k] (1 : AddMonoidAlgebra k Λ)) ⊗ₜ AddMonoidAlgebra.single χ 1 ∈
              (orderShear T).range := by
          induction ht using Submodule.mul_induction_on' with
          | add x _ y _ hx hy => rw [add_tmul, add_tmul]; exact add_mem hx hy
          | mem_mul_mem x hx y hy =>
            refine ⟨⟨_, hT hx⟩ ⊗ₜ ⟨_, hT hy⟩, (HopfAlgebra.orderShear_tmul ..).trans ?_⟩
            rw [cofree_coact_single]
            simp [AddMonoidAlgebra.one_def]
        have h := Subalgebra.smul_mem _ (key 1 (by
          rw [← Units.val_mul, ← map_mul, ← ofAdd_add, neg_add_cancel]; exact h1)) r
        rw [← tmul_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one] at h
        exact h
  obtain ⟨U, f, hf, hfT, hU⟩ : ∃ (U : AffineTorsor k (AddMonoidAlgebra k Λ) S)
      (f : U →ₐ[S] K ⊗[k] AddMonoidAlgebra k Λ), Function.Injective f ∧ f.range = T ∧
        ∀ χ u, u ∈ torusWeight U χ ↔ (cofree k (AddMonoidAlgebra k Λ) K).coact (f u) =
          f u ⊗ₜ AddMonoidAlgebra.single χ 1 :=
    ⟨orderTorsor hO isNormalizedIntegral_characterCoefficient, T.val, Subtype.val_injective,
      T.range_val, fun χ (t : T) ↦ (HopfAlgebra.injective_map_val T).eq_iff.symm.trans
        (Eq.congr_left (hO.map_action_coact t))⟩
  have hl (χ : Λ) : Function.Injective (l χ) := fun x y h ↦ by
    have h := congrArg (legContract (characterCoefficient k χ)) h
    simpa [l, characterCoefficient_single] using h
  refine ⟨U, fun χ ↦ ⟨(Submodule.equivMapOfInjective _ (hl χ) _).trans ((LinearEquiv.ofEq _ _
    (le_antisymm ?_ ?_)).trans (Submodule.equivMapOfInjective f.toLinearMap hf _).symm)⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu⟩ := hfT.ge (hT hx)
    exact ⟨u, (hU χ u).2 (hu ▸ cofree_coact_single _ χ), hu⟩
  · rintro _ ⟨u, hu, rfl⟩
    have key (t : K ⊗[k] AddMonoidAlgebra k Λ) :
        weightPart (cofree k (AddMonoidAlgebra k Λ) K) χ t =
          legContract (characterCoefficient k χ) t ⊗ₜ AddMonoidAlgebra.single χ 1 := by
      rw [weightPart, reynolds_apply]
      induction t with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, add_tmul]
      | tmul x h =>
        induction h using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add h h' hh hh' =>
          rw [tmul_add, map_add, map_add, map_add, hh, hh', map_add, add_tmul]
        | single ψ r =>
          have h : x ⊗ₜ[k] AddMonoidAlgebra.single ψ r =
              (r • x) ⊗ₜ AddMonoidAlgebra.single ψ (1 : k) := by
            rw [smul_tmul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [h, cofree_coact_single]
          by_cases hψ : ψ = χ
          · subst hψ
            simp [characterCoefficient_single]
          · simp [characterCoefficient_single, hψ]
    have h := key (f u)
    rw [weightPart, reynolds_apply, (hU χ u).1 hu] at h
    refine ⟨_, hc (hfT.le ⟨u, rfl⟩) χ, h.symm.trans ?_⟩
    simp [characterCoefficient_single]

/-- **A torsor of a split torus over a domain** whose functions of the weights of a basis are
prescribed invertible modules. -/
theorem exists_torusTorsor [IsDomain S] {ι : Type*} (b : Module.Basis ι ℤ Λ) (M : ι → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module S (M i)] [∀ i, Module.Invertible S (M i)] :
    ∃ U : AffineTorsor k (AddMonoidAlgebra k Λ) S,
      ∀ i, Nonempty (M i ≃ₗ[S] torusWeight U (b i)) := by
  have h (i) : ∃ I : (Submodule S (FractionRing S))ˣ, Nonempty (M i ≃ₗ[S] I) := by
    have h : CommRing.Pic.mk S (M i) ∈ CommRing.relPic S (FractionRing S) := by
      rw [CommRing.relPic_eq_top]
      trivial
    rw [← Submodule.range_unitsToPic] at h
    obtain ⟨I, hI⟩ := h
    exact ⟨I, ⟨(CommRing.Pic.mk_eq_iff.1 hI.symm).some.trans (Submodule.unitsToPicEquiv I)⟩⟩
  choose I hI using h
  let _ : CommGroup (Submodule S (FractionRing S))ˣ := inferInstance
  let J : Λ →+ Additive (Submodule S (FractionRing S))ˣ :=
    (b.constr ℤ fun i ↦ Additive.ofMul (I i)).toAddMonoidHom
  have hJ (i) : J (b i) = Additive.ofMul (I i) :=
    b.constr_basis ℤ (fun i ↦ Additive.ofMul (I i)) i
  obtain ⟨U, hU⟩ := exists_torusTorsor_of_units (k := k) J.toMultiplicativeLeft
  exact ⟨U, fun i ↦ ⟨(hI i).some.trans ((LinearEquiv.ofEq _ _ (congrArg
    (fun u ↦ (u.toMul : Submodule S (FractionRing S))) (hJ i).symm)).trans (hU (b i)).some)⟩⟩

end SatakeTheory.CoarseFunctor
