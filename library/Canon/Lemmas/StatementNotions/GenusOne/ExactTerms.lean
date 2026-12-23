/-
The modules of an exact complex of a finite covering.
-/
import Canon.Lemmas.Algebra.LeadingKoszul.Dimension
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.Resolution
import Canon.Lemmas.StatementNotions.GenusOne.Cochains

/-!
# The augmentation of an exact complex

Lemmas only: let the complex of a finite covering, with values in the submodules `G t`, be exact.
What holds for all `G t` with `t` not empty holds for the augmentation `G ∅`.

## Main results

* `StatementNotions.GenusOne.IsExact.hasProjectiveDimensionLT`: projective dimension.
* `StatementNotions.GenusOne.IsExact.flat`: flatness.
-/

universe u

open CategoryTheory

namespace StatementNotions.GenusOne

variable {E W : Type u} [Ring E] [AddCommGroup W] [Module E W] {κ : Type} [Fintype κ]
  [LinearOrder κ] {G : Finset κ → Submodule E W}

/-- **What the terms have, the augmentation has**, for properties of modules that pass to retracts,
finite products and kernels of surjections. -/
theorem IsExact.of_forall_nonempty (hG : Monotone G) (h : IsExact G)
    (motive : ∀ (M : Type u) [AddCommGroup M] [Module E M], Prop)
    (retract : ∀ {M N : Type u} [AddCommGroup M] [Module E M] [AddCommGroup N] [Module E N]
      (i : M →ₗ[E] N) (p : N →ₗ[E] M), (∀ x, p (i x) = x) → motive N → motive M)
    (pi : ∀ M : Finset κ → Submodule E W, (∀ t, motive (M t)) → motive (∀ t, M t))
    (ker : ∀ {M N : Type u} [AddCommGroup M] [Module E M] [AddCommGroup N] [Module E N]
      (f : M →ₗ[E] N), Function.Surjective f → motive M → motive N → motive (LinearMap.ker f))
    (bot : motive (⊥ : Submodule E W)) (hterm : ∀ t, t.Nonempty → motive (G t)) :
    motive (G ∅) := by
  have hterms : ∀ i < Fintype.card κ, motive (cochains G i) := fun i hi => by
    let M : Finset κ → Submodule E W := fun t => if t.card + i = Fintype.card κ then G t else ⊥
    refine retract (N := ∀ t, M t)
      (LinearMap.pi fun t => ((LinearMap.proj t).comp (Submodule.subtype _)).codRestrict (M t)
        fun c => c.2 t trivial)
      ((LinearMap.pi fun t => (M t).subtype ∘ₗ LinearMap.proj t).codRestrict _
        fun c t _ => (c t).2) (fun c => rfl) (pi M fun t => ?_)
    by_cases ht : t.card + i = Fintype.card κ
    · have : M t = G t := if_pos ht
      rw [this]
      exact hterm t (Finset.card_pos.1 (by omega))
    · have : M t = ⊥ := if_neg ht
      rw [this]
      exact bot
  have hrange : ∀ i < Fintype.card κ, motive (LinearMap.range (cochainsMap hG i)) := fun i hi => by
    induction i with
    | zero =>
      rw [h.range_cochainsMap_zero hG]
      exact retract (M := (⊤ : Submodule E (cochains G 0))) (N := cochains G 0)
        (⊤ : Submodule E (cochains G 0)).subtype
        ((LinearMap.id : cochains G 0 →ₗ[E] cochains G 0).codRestrict ⊤ fun _ => trivial)
        (fun _ => rfl) (hterms 0 hi)
    | succ i ih =>
      have h₁ : motive (cochains G (i + 1)) := hterms _ hi
      have h₂ : motive (LinearMap.range (cochainsMap hG i)) := ih (by omega)
      have h₃ := ker (M := cochains G (i + 1)) (N := LinearMap.range (cochainsMap hG i))
        (cochainsMap hG i).rangeRestrict (LinearMap.surjective_rangeRestrict _) h₁ h₂
      rwa [LinearMap.ker_rangeRestrict, h.ker_cochainsMap hG] at h₃
  obtain hκ | hκ := Nat.eq_zero_or_pos (Fintype.card κ)
  · have := Fintype.card_eq_zero_iff.1 hκ
    have h₀ : ∀ x ∈ G ∅, x = 0 := fun x hx => by
      obtain ⟨b, -, hb⟩ := h (fun _ => x) (fun t => by rwa [t.eq_empty_of_isEmpty])
        (funext fun t => by rw [t.eq_empty_of_isEmpty, coboundary_empty, Pi.zero_apply])
      exact (congrFun hb ∅).symm.trans (coboundary_empty b)
    exact retract (M := G ∅) (N := (⊥ : Submodule E W)) 0 0
      (fun x => Subtype.ext (h₀ x x.2).symm) bot
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hκ.ne'
    have hinj : LinearMap.ker (cochainsMap hG n) = ⊥ := by
      rw [h.ker_cochainsMap hG, LinearMap.range_eq_bot]
      refine LinearMap.ext fun c => ?_
      have : c = 0 := Subtype.ext (funext fun t =>
        (congrFun (mem_cochains_iff.1 c.2).2 t).symm.trans (if_neg (by omega)))
      rw [this, map_zero, map_zero]
    let e := LinearEquiv.ofInjective (cochainsMap hG n) (LinearMap.ker_eq_bot.1 hinj)
    let i : G ∅ →ₗ[E] cochains G (n + 1) :=
      (LinearMap.single E (fun _ : Finset κ => W) ∅ ∘ₗ (G ∅).subtype).codRestrict _ fun x =>
        mem_cochains_iff.2 ⟨fun t => by
          obtain rfl | ht := eq_or_ne t ∅
          · simp
          · simp [ht], funext fun t => by
          obtain rfl | ht := eq_or_ne t ∅
          · exact if_pos (by rw [Finset.card_empty]; omega)
          · simp [part, ht]⟩
    let p : cochains G (n + 1) →ₗ[E] G ∅ :=
      (LinearMap.proj ∅ ∘ₗ (cochains G (n + 1)).subtype).codRestrict _ fun c =>
        (mem_cochains_iff.1 c.2).1 ∅
    refine retract (M := G ∅) (N := LinearMap.range (cochainsMap hG n)) (e ∘ₗ i) (p ∘ₗ e.symm)
      (fun x => ?_) (hrange n (by omega))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      e.symm_apply_apply]
    exact Subtype.ext (Pi.single_eq_same (M := fun _ : Finset κ => W) ∅ x.1)

/-- **The projective dimension of the augmentation** is at most that of the terms. -/
theorem IsExact.hasProjectiveDimensionLT (hG : Monotone G) (h : IsExact G) {n : ℕ}
    (hn : ∀ t, t.Nonempty → HasProjectiveDimensionLT (ModuleCat.of E (G t)) n) :
    HasProjectiveDimensionLT (ModuleCat.of E (G ∅)) n := by
  refine h.of_forall_nonempty hG (fun M _ _ => HasProjectiveDimensionLT (ModuleCat.of E M) n)
    (fun i p hip hN => ?_) (fun M hM => ?_) (fun f hf hM hN => ?_) ?_ hn
  · exact (⟨ModuleCat.ofHom i, ModuleCat.ofHom p, ModuleCat.hom_ext (LinearMap.ext hip)⟩ :
      Retract (ModuleCat.of E _) (ModuleCat.of E _)).hasProjectiveDimensionLT n
  · exact ModuleCat.hasProjectiveDimensionLT_pi (fun t => ModuleCat.of E (M t)) n hM
  · exact (LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₁ n hM
      (hasProjectiveDimensionLT_of_ge _ n _ (Nat.le_succ n))
  · have := (ModuleCat.isZero_of_subsingleton
      (ModuleCat.of E (⊥ : Submodule E W))).hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 n (Nat.zero_le n)

/-- The augmentation is flat if the terms are. -/
theorem IsExact.flat {R : Type u} [CommRing R] [Module R W] {G : Finset κ → Submodule R W}
    (hG : Monotone G) (h : IsExact G) (hn : ∀ t, t.Nonempty → Module.Flat R (G t)) :
    Module.Flat R (G ∅) := by
  refine h.of_forall_nonempty hG (fun M _ _ => Module.Flat R M)
    (fun i p hip hN => ?_) (fun M hM => ?_) (fun f hf hM hN => ?_) ?_ hn
  · exact Module.Flat.of_retract i p (LinearMap.ext hip)
  · exact Module.Flat.of_linearEquiv
      (DirectSum.linearEquivFunOnFintype R (Finset κ) fun t => M t).symm
  · exact Module.Flat.ker_of_surjective f hf
  · infer_instance

end StatementNotions.GenusOne
