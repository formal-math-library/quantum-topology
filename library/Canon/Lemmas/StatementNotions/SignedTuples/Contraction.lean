/-
Contracting complexes of signed tuples by adding an element.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.AddedEntries
import Mathlib.Algebra.Exact.Basic

/-!
# Contracting complexes of signed tuples

If the labels of every nonempty set without `D` extend uniquely to the set with `D`, then adding `D`
contracts the complex of signed tuples in positive degrees.

## Main results

* `PLBlob.SignedTuples.exact_boundary`: the complex is exact in positive degrees.
-/

open CategoryTheory Opposite Function FurtherProofs.BlobAction

universe u v w

namespace PLBlob.SignedTuples

variable {k : Type w} [CommRing k] {β : Type v} [DecidableEq β]
  {V : (Finset β)ᵒᵖ ⥤ ModuleCat.{u} k} {D : β}

/-- Linear maps agree if they agree on the tuples without `D` and on those that start with `D`. -/
theorem hom_ext_addFirst {m : ℕ} {A : Type*} [AddCommGroup A] [Module k A]
    {f g : Chains V (m + 1) →ₗ[k] A}
    (h₁ : ∀ B, D ∉ entries B → ∀ x, f (gen V B le_rfl x) = g (gen V B le_rfl x))
    (h₂ : ∀ (B : Fin m ↪ β) (hD : D ∉ entries B) (x : V.obj (op (insert D (entries B)))),
      f (gen V (addFirst B hD) (entries_addFirst B hD).le x) =
        g (gen V (addFirst B hD) (entries_addFirst B hD).le x)) : f = g := by
  refine hom_ext fun B x => ?_
  by_cases hD : D ∈ entries B
  · obtain ⟨B, hD', σ, rfl⟩ := exists_reorder_addFirst hD
    have e := (entries_reorder (addFirst B hD') σ).trans (entries_addFirst B hD')
    have hx : gen V (reorder (addFirst B hD') σ) le_rfl x =
        (Equiv.Perm.sign σ : ℤ) • gen V (addFirst B hD') (entries_addFirst B hD').le
          (res V e.ge x) := by
      rw [← gen_reorder, gen_res]
    rw [hx, map_zsmul, map_zsmul, h₂]
  · exact h₁ B hD x

/-- **Contraction by adding an element.**  If the labels of the nonempty sets without `D` extend
uniquely to the sets with `D`, and those of the empty set in at most one way, then the complex is
exact in positive degrees. -/
theorem exact_boundary
    (hinj : ∀ S, D ∉ S → Injective (res V (Finset.subset_insert D S)))
    (hsurj : ∀ S : Finset β, S.Nonempty → D ∉ S → Surjective (res V (Finset.subset_insert D S)))
    (m : ℕ) : Exact (boundary V (m + 1)) (boundary V m) := by
  classical
  refine fun z => ⟨fun hz => ?_, fun ⟨y, hy⟩ => hy ▸ LinearMap.congr_fun (boundary_comp V m) y⟩
  have h (S : Finset β) : ∃ a : V.obj (op S) →ₗ[k] V.obj (op (insert D S)), D ∉ S →
      S.Nonempty → ∀ y, a (res V (Finset.subset_insert D S) y) = y := by
    by_cases hS : S.Nonempty ∧ D ∉ S
    · let e := LinearEquiv.ofBijective _ ⟨hinj S hS.2, hsurj S hS.1 hS.2⟩
      exact ⟨e.symm, fun _ _ y => e.symm_apply_apply y⟩
    · exact ⟨0, fun hD h => absurd ⟨h, hD⟩ hS⟩
  choose a ha using h
  have hz' : boundary V (m + 1) (addEntry a (m + 1) z) =
      bracket (boundary V) (addEntry a) (m + 1) z := by
    rw [bracket, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hz, map_zero,
      add_zero]
  cases m with
  | zero =>
    let B₀ : Fin 0 ↪ β := .ofIsEmpty
    have h₀ : D ∉ entries B₀ := by simp
    let N := LinearMap.range (gen V (addFirst B₀ h₀) (entries_addFirst B₀ h₀).le)
    have hN (B : Fin 0 ↪ β) (hD : D ∉ entries B) (x) :
        gen V (addFirst B hD) (entries_addFirst B hD).le x ∈ N := by
      obtain rfl := Subsingleton.elim B B₀
      exact ⟨x, rfl⟩
    have key : N.mkQ ∘ₗ bracket (boundary V) (addEntry a) 1 = N.mkQ := by
      refine hom_ext_addFirst (D := D) (fun B hD x => ?_) fun B hD x => ?_
      · obtain ⟨y, rfl⟩ := hsurj _ ⟨B 0, by simp⟩ hD x
        rw [LinearMap.comp_apply, bracket_addEntry hD, ha _ hD ⟨B 0, by simp⟩, gen_res, map_add,
          add_eq_left]
        exact (Submodule.Quotient.mk_eq_zero N).2 (sum_mem fun i _ => N.smul_mem _ (hN _ _ _))
      · rw [LinearMap.comp_apply, bracket_addEntry_addFirst]
        exact ((Submodule.Quotient.mk_eq_zero N).2 (hN _ _ _)).trans
          ((Submodule.Quotient.mk_eq_zero N).2 (hN _ _ _)).symm
    obtain ⟨w, hw⟩ : z - boundary V 1 (addEntry a 1 z) ∈ N :=
      (Submodule.Quotient.eq N).1 ((LinearMap.congr_fun key z).symm.trans (congrArg _ hz'.symm))
    have h2 : boundary V 0 (gen V (addFirst B₀ h₀) (entries_addFirst B₀ h₀).le w) = 0 := by
      rw [hw, map_sub, hz, zero_sub, neg_eq_zero]
      exact LinearMap.congr_fun (boundary_comp V 0) _
    have h3 : w = 0 := by
      have he : entries B₀ ⊆ ∅ := by simp
      rw [boundary_gen, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
        gen_congr V (forget_addFirst_zero h₀) _ (Finset.subset_insert D _)] at h2
      have h4 := congrArg (res V he ∘ₗ toEmpty V) h2
      rw [LinearMap.comp_apply, toEmpty, lift_gen, res_res, res_res, map_zero] at h4
      exact hinj _ h₀ (h4.trans (map_zero _).symm)
    rw [h3, map_zero] at hw
    exact ⟨_, (sub_eq_zero.1 hw.symm).symm⟩
  | succ m =>
    have key : bracket (boundary V) (addEntry a) (m + 2) = LinearMap.id := by
      refine hom_ext_addFirst (D := D) (fun B hD x => ?_) fun B hD x => ?_
      · obtain ⟨y, rfl⟩ := hsurj _ ⟨B 0, by simp⟩ hD x
        rw [bracket_addEntry hD, ha _ hD ⟨B 0, by simp⟩, Finset.sum_eq_zero fun i _ => ?_, add_zero,
          LinearMap.id_apply, gen_res]
        rw [res_res, ← res_res V (Finset.insert_subset_insert D (entries_subset _ B))
          (Finset.subset_insert D _), ha _ (notMem_entries_forget hD i) ⟨forget B i 0, by simp⟩,
          sub_self, map_zero, smul_zero]
      · rw [bracket_addEntry_addFirst, ha _ hD ⟨B 0, by simp⟩, LinearMap.id_apply]
    exact ⟨_, hz'.trans (LinearMap.congr_fun key z)⟩

end PLBlob.SignedTuples
