import Canon.Lemmas.MainEquivalence.Doubled.BlockLevi
import Canon.Lemmas.MainEquivalence.Groups.BlockCharacters
import Canon.Lemmas.MainEquivalence.Groups.DoubledLevi
import Canon.Lemmas.MainEquivalence.Groups.DualIsogeny
import Canon.Lemmas.MainEquivalence.Groups.SimpleFactor
import Canon.Lemmas.MainEquivalence.Groups.Swap
import Canon.Lemmas.MainEquivalence.LeviDatum.RadicalCoroots
import Canon.Lemmas.MainEquivalence.Torus.DualPinning
import Canon.Lemmas.MainEquivalence.TypeA.DualGroup

/-!
# The doubled group of a special linear group

The Levi subgroup of the special linear group `SL₂ₙ` with two equal blocks is a doubled group of
`SLₙ`.  Its dual group is the Levi subgroup of `PGL₂ₙ` with two equal blocks.

## Main results

* `MainEquivalence.exists_isBlockLevi`
-/

noncomputable section

open HopfAlgebra Module TensorProduct SatakeTheory.Parabolic

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}

/-- **The doubled group of a simply connected group of type `A`**: the Levi subgroup of `SL₂ₙ` with
two equal blocks is a doubled group of `SLₙ`. -/
theorem exists_isBlockLevi (hG : IsReductive k H) (hGd : IsReductive k Hd) (hdual : P.IsDual Pd)
    {n : ℕ} {a : Fin n → Λ} (ha : IsTypeA P a)
    (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤) :
    ∃ (H₂ Λ₂ Hd₂ Z : Type u) (_ : CommRing H₂) (_ : HopfAlgebra k H₂) (_ : Algebra.FiniteType k H₂)
      (_ : ConnectedSpace (PrimeSpectrum H₂)) (_ : AddCommGroup Λ₂) (_ : Module.Free ℤ Λ₂)
      (_ : Module.Finite ℤ Λ₂) (_ : CommRing Hd₂) (_ : HopfAlgebra k Hd₂)
      (_ : Algebra.FiniteType k Hd₂) (_ : ConnectedSpace (PrimeSpectrum Hd₂)) (_ : AddCommGroup Z)
      (_ : Module.Free ℤ Z) (_ : Module.Finite ℤ Z) (P₂ : Pinning k H₂ Λ₂)
      (Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)) (hG₂ : HopfAlgebra.IsReductive k H₂)
      (hGd₂ : HopfAlgebra.IsReductive k Hd₂) (l : Λ₂ →+ ℤ) (hl : P₂.IsDominant l)
      (m : Module.Dual ℤ Λ₂ →+ ℤ) (hm : Pd₂.IsDominant m)
      (M : DoubledGroup Z P Pd (leviPinning hG₂ P₂ hl) (leviPinning hGd₂ Pd₂ hm))
      (β : Fin n → Module.Dual ℤ Λ) (β' : Fin (2 * n + 1) → Module.Dual ℤ Λ₂),
      P₂.IsDual Pd₂ ∧ (leviPinning hG₂ P₂ hl).IsDual (leviPinning hGd₂ Pd₂ hm) ∧
        P₂.toBorelTorus.radicalCoroots l = l ∧ M.IsBlockLevi Pd₂ m β β' := by
  -- the special linear group, its dual and the Levi subgroups
  obtain ⟨hG₂, _, Λ₂, _, _, _, P₂, α', hα', hsc', -⟩ :=
    exists_isTypeA_specialLinear (k := k) (m := 2 * n + 1)
  obtain ⟨Hd₂, _, _, Pd₂, ⟨hGd₂, _⟩, hdual₂⟩ := exists_isDual hG₂ P₂
  have : Algebra.Smooth k Hd₂ := hGd₂.1
  obtain ⟨ω, hω⟩ := exists_basis_isCoroot hG hP ha.injective ha.range_eq
  obtain ⟨ω', hω'⟩ := exists_basis_isCoroot hG₂ hsc' hα'.injective hα'.range_eq
  have hA (i j) : ω'.coord j (α' i) = CartanMatrix.A (2 * n + 1) i j :=
    hα'.coroot_apply i j _ (hω' j)
  obtain ⟨l', hlα⟩ := exists_middle_coweight hA
  have hl' : P₂.IsDominant l' := positiveRoots_subset_of_add hG₂ P₂ (S := {β | 0 ≤ l' β}) (by
      rw [← hα'.range_eq]
      rintro _ ⟨i, rfl⟩
      rw [Set.mem_ofPred_eq, hlα]
      split_ifs <;> decide) fun β hβ γ hγ _ => by
    obtain ⟨i, rfl⟩ := hα'.range_eq.ge hγ
    rw [Set.mem_ofPred_eq, map_add, hlα]
    exact add_nonneg hβ (by split_ifs <;> decide)
  obtain ⟨l, hl₁⟩ : ∃ l, l = P₂.toBorelTorus.radicalCoroots l' := ⟨_, rfl⟩
  have hl₂ {α} (hα : α ∈ P₂.positiveRoots) := hl₁ ▸ BorelTorus.apply_radicalCoroots hG₂ hl' hα
  have hl : P₂.IsDominant l := fun α hα => (hl₂ hα).1
  have hl₀ (i) : l (α' i) = 0 ↔ (i : ℕ) ≠ n := by
    rw [(hl₂ (P₂.simpleRoots_subset (hα'.range_eq ▸ Set.mem_range_self i))).2, hlα]
    split_ifs with h <;> simp [h]
  obtain ⟨m, hm, hlm⟩ := exists_isDominant_dual hGd₂ hdual₂ hl
  have hdual' := isDual_leviPinning hG₂ hGd₂ hdual₂ hl hm hlm
  have hβ := ha.dual hdual hω
  have hβ' := hα'.dual hdual₂ hω'
  -- the torus and the products
  obtain ⟨T, hT, -⟩ := exists_torusPinning (ULift.{u} ℤ) k
  have hT' : Function.Injective T.torus := hT ▸ Function.injective_id
  obtain ⟨Td, hTd, hTd'⟩ := exists_isDual_torus hT'
  have := finiteType_addMonoidAlgebra k (ULift.{u} ℤ)
  have := finiteType_addMonoidAlgebra k (Module.Dual ℤ (ULift.{u} ℤ))
  have := connectedSpace_addMonoidAlgebra k (ULift.{u} ℤ)
  have := connectedSpace_addMonoidAlgebra k (Module.Dual ℤ (ULift.{u} ℤ))
  have hZ := isReductive_addMonoidAlgebra k (ULift.{u} ℤ)
  have hZd := isReductive_addMonoidAlgebra k (Module.Dual ℤ (ULift.{u} ℤ))
  obtain ⟨hGG, _⟩ := isReductive_tensorProduct hG hG
  have : Algebra.Smooth k (H ⊗[k] H) := hGG.1
  obtain ⟨hGGd, _⟩ := isReductive_tensorProduct hGd hGd
  have : Algebra.Smooth k (Hd ⊗[k] Hd) := hGGd.1
  obtain ⟨hQ₀, _⟩ := isReductive_tensorProduct hGG hZ
  obtain ⟨hQd₀, _⟩ := isReductive_tensorProduct hGGd hZd
  obtain ⟨PP, hPP⟩ := exists_isProduct hG hG P P (j₁ := .inl Λ Λ) (j₂ := .inr Λ Λ) <| by
    rw [AddMonoidHom.coprod_inl_inr]
    exact Function.bijective_id
  obtain ⟨Q, hQ⟩ := exists_isProduct hGG hZ PP T (j₁ := .inl (Λ × Λ) (ULift.{u} ℤ))
    (j₂ := .inr (Λ × Λ) (ULift.{u} ℤ)) <| by
      rw [AddMonoidHom.coprod_inl_inr]
      exact Function.bijective_id
  obtain ⟨PPd, hPPd⟩ := exists_isProduct (X := Module.Dual ℤ (Λ × Λ)) hGd hGd Pd Pd
    (j₁ := (LinearMap.fst ℤ Λ Λ).dualMap.toAddMonoidHom)
    (j₂ := (LinearMap.snd ℤ Λ Λ).dualMap.toAddMonoidHom)
    (Module.dualProdDualEquivDual ℤ _ _).bijective
  obtain ⟨Qd, hQd⟩ := exists_isProduct (X := Module.Dual ℤ ((Λ × Λ) × ULift.{u} ℤ)) hGGd hZd PPd Td
    (j₁ := (LinearMap.fst ℤ (Λ × Λ) (ULift.{u} ℤ)).dualMap.toAddMonoidHom)
    (j₂ := (LinearMap.snd ℤ (Λ × Λ) (ULift.{u} ℤ)).dualMap.toAddMonoidHom)
    (Module.dualProdDualEquivDual ℤ _ _).bijective
  -- the isogenies
  obtain ⟨φ, f, hφ, hf⟩ := exists_isIsogeny_levi hG hG₂ ha hP hα' hsc' hl hl₀ (by simp) hT' hPP hQ
  have hL := isReductive_levi hG₂ P₂.toBorelTorus l
  have hLd := isReductive_levi hGd₂ Pd₂.toBorelTorus m
  obtain ⟨φd, hφd⟩ := hφ.exists_dual hQ₀ hL
    (hQ.isDual hGG hZ hGGd hZd (hPP.isDual hG hG hGd hGd hdual hdual hPPd) hTd hQd) hdual' hQd₀ hLd
  have hQs : Algebra.Smooth k ((H ⊗[k] H) ⊗[k] AddMonoidAlgebra k (ULift.{u} ℤ)) := hQ₀.1
  have hLs : Algebra.Smooth k (_ ⧸ fixedIdeal (innerAction P₂.torus) l) := hL.1
  have h₁ (i : Fin n) (x) : ω'.coord ⟨i, by omega⟩ x = ω.coord i (f x).1.1 := by
    have h₁ : Q.IsCoroot ((a i, 0), 0) (((ω.coord i).toAddMonoidHom.comp
        (AddMonoidHom.fst Λ Λ)).comp (AddMonoidHom.fst (Λ × Λ) (ULift.{u} ℤ))) :=
      hQ.isCoroot_left (hPP.isCoroot_left (hω i) rfl
        (AddMonoidHom.ext fun x => map_zero (ω.coord i))) rfl
          (AddMonoidHom.ext fun x => map_zero (ω.coord i))
    have h₂ := isCoroot_leviPinning hG₂ hl ((hl₀ _).2 i.2.ne) (hω' ⟨i, by omega⟩)
    exact DFunLike.congr_fun (h₂.unique _ (hφ.isCoroot_comp h₂.1 ((hf i).1.symm ▸ h₁))) x
  have h₂ (i : Fin n) (x) : ω'.coord ⟨n + 1 + i, by omega⟩ x = ω.coord i (f x).1.2 := by
    have h₁ : Q.IsCoroot ((0, a i), 0) (((ω.coord i).toAddMonoidHom.comp
        (AddMonoidHom.snd Λ Λ)).comp (AddMonoidHom.fst (Λ × Λ) (ULift.{u} ℤ))) :=
      hQ.isCoroot_left (hPP.isCoroot_right (hω i)
        (AddMonoidHom.ext fun x => map_zero (ω.coord i)) rfl) rfl
          (AddMonoidHom.ext fun x => map_zero (ω.coord i))
    have h₂ := isCoroot_leviPinning hG₂ hl
      ((hl₀ ⟨n + 1 + i, by omega⟩).2 (by simp; omega)) (hω' _)
    exact DFunLike.congr_fun (h₂.unique _ (hφ.isCoroot_comp h₂.1 ((hf i).2.symm ▸ h₁))) x
  have hm₀ (i) : m (ω'.coord i) = 0 ↔ (i : ℕ) ≠ n :=
    (hlm _ (hα'.range_eq ▸ Set.mem_range_self i) _ (hω' i)).symm.trans (hl₀ i)
  obtain ⟨δ, -, -, -, -, -, -, -, -, -, hδ, -⟩ := exists_swap hGd hGd₂ hβ (closure_range_coord ω)
    hβ' (closure_range_coord ω') hm hm₀ hPPd hQd hφd fun i =>
      ⟨LinearMap.ext fun x => (h₁ i x).symm, LinearMap.ext fun x => (h₂ i x).symm⟩
  have hf₀ (i : Fin (2 * n + 1)) (hi : (i : ℕ) ≠ n) : (f (α' i)).2 = 0 := by
    obtain ⟨j, rfl | rfl⟩ := exists_index hi
    exacts [congrArg Prod.snd (hf j).1, congrArg Prod.snd (hf j).2]
  let M : DoubledGroup (ULift.{u} ℤ) P Pd (leviPinning hG₂ P₂ hl) (leviPinning hGd₂ Pd₂ hm) :=
    { hom := φ
      characters := f
      dualHom := φd
      fst := φd.comp ((FDComod.includeLeftBialgHom k _ _).comp (FDComod.includeLeftBialgHom k _ _))
      snd := φd.comp ((FDComod.includeLeftBialgHom k _ _).comp (FDComod.includeRightBialgHom k _ _))
      diagonal := δ
      exists_isIsogeny := ⟨PP, T, Q, hPP, hT', hQ, hφ⟩
      exists_isIsogeny_dual := ⟨PPd, Td, Qd, hPPd, hTd', hQd, hφd⟩
      exists_mem_range := exists_mem_range_of_coord h₁ h₂
      mem_range := mem_range_of_map_eq_zero h₁ h₂ hA hf₀
      fst_apply := fun a => rfl
      snd_apply := fun a => rfl
      diagonal_apply := hδ }
  exact ⟨_, _, Hd₂, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, P₂, Pd₂, hG₂, hGd₂, l, hl, m, hm,
    M, fun i => ω.coord i, fun i => ω'.coord i, hdual₂, hdual',
    hl₁ ▸ BorelTorus.radicalCoroots_radicalCoroots hG₂ hl',
    ⟨hβ, closure_range_coord ω, hβ', closure_range_coord ω', hm₀, h₁, h₂⟩⟩

end MainEquivalence
