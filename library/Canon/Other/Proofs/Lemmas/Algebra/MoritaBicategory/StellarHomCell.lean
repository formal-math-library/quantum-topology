import Canon.Other.Proofs.Algebra.MoritaBicategory.StellarHom
import Canon.Other.Proofs.Lemmas.Algebra.MoritaBicategory.ContextIso

/-!
# 2-morphisms of stellar algebras from maps of bimodules

A map between the bimodules of two 1-morphisms of stellar algebras which is compatible with the
isomorphisms on the inverse bimodules of the transferred contexts is bijective, and is the map of
exactly one 2-morphism.
-/

open CategoryTheory Bicategory

universe u

namespace Canon.StellarHom

open Alg2

variable {k : Type u} [CommRing k] {A B : Alg2 k} {S : StellarStructure A} {T : StellarStructure B}
  {f g : StellarHom S T}

/-- A map of bimodules compatible with the isomorphisms on the inverses of the transferred
contexts. -/
def IsInvCompatible (φ : f.context.hom ⟶ g.context.hom) : Prop :=
  ∀ y n x, app g.iso.invIso.hom (transferMkInv g.context S.context (app φ y) n (app φ x)) =
    app f.iso.invIso.hom (transferMkInv f.context S.context y n x)

/-- The map of a 2-morphism is compatible. -/
lemma Hom₂.isInvCompatible (α : Hom₂ f g) : IsInvCompatible α.iso.homIso.hom := fun y n x => by
  have h := congrArg
    (fun γ => app γ.invIso.hom (transferMkInv f.context S.context y n x)) α.comp_iso
  rw [app_trans_invIso, app_transferCongr_invIso] at h
  exact h

variable {φ : f.context.hom ⟶ g.context.hom}

/-- A compatible map has trivial kernel. -/
lemma IsInvCompatible.injective (hφ : IsInvCompatible φ) : Function.Injective (app φ) := by
  refine (injective_iff_map_eq_zero (app φ)).2 fun p hp => ?_
  have h0 : ∀ n x, transferMkInv f.context S.context p n x = 0 := fun n x => by
    have h := hφ p n x
    rw [hp, ← transferMkInvMap_apply, map_zero, LinearMap.zero_apply, LinearMap.zero_apply,
      map_zero] at h
    have h' := congrArg (app f.iso.invIso.inv) h.symm
    rwa [app_inv_app_hom, map_zero] at h'
  have h1 : ∀ x' m, ract S.context.hom m (unitPairing f.context x' p) = 0 := fun x' m => by
    refine eq_of_counitPairing_right S.context fun n => ?_
    rw [LinearMap.map_zero₂]
    apply (opLin A).symm.injective
    rw [map_zero]
    refine eq_of_lact_inv f.context fun y => ?_
    rw [LinearMap.map_zero₂]
    refine eq_of_counitPairing_left f.context fun x => ?_
    have h := counitPairing_transferContext f.context y m x' p n x
    rw [h0, map_zero] at h
    rw [map_zero]
    exact ((opLin B).map_eq_zero_iff).1 h.symm
  have h2 : ∀ x', unitPairing f.context x' p = 0 := fun x' => by
    have h : ∀ a : A, a * unitPairing f.context x' p = 0 := fun a => by
      induction a using unitPairing_induction S.context with
      | zero => simp
      | pairing n m => rw [← unitPairing_ract, h1, map_zero]
      | add a b ha hb => rw [add_mul, ha, hb, add_zero]
    simpa using h 1
  refine eq_of_counitPairing_right f.context fun x => ?_
  rw [LinearMap.map_zero₂]
  have hB : ∀ b : B, b * counitPairing f.context p x = 0 := fun b => by
    induction b using counitPairing_induction f.context with
    | zero => simp
    | pairing q y => rw [← counitPairing_lact, pairing_assoc, h2, map_zero, LinearMap.map_zero₂]
    | add b c hb hc => rw [add_mul, hb, hc, add_zero]
  simpa using hB 1

/-- A compatible map is surjective. -/
lemma IsInvCompatible.surjective (hφ : IsInvCompatible φ) : Function.Surjective (app φ) := by
  intro p'
  have hb : ∀ (b : opp B) (q : space g.context.hom),
      ∃ p, app φ p = lact g.context.hom ((opLin B).symm b) q := fun b => by
    induction b using counitPairing_induction (transferContext g.context S.context) with
    | zero => exact fun q => ⟨0, by simp⟩
    | add b c hb hc =>
      intro q
      obtain ⟨p, hp⟩ := hb q
      obtain ⟨r, hr⟩ := hc q
      exact ⟨p + r, by rw [map_add, map_add, LinearMap.map_add₂, hp, hr]⟩
    | pairing z w =>
      induction z using transferMk_induction with
      | zero => exact fun q => ⟨0, by simp⟩
      | add z z' hz hz' =>
        intro q
        obtain ⟨p, hp⟩ := hz q
        obtain ⟨r, hr⟩ := hz' q
        exact ⟨p + r, by rw [map_add, LinearMap.map_add₂, map_add, LinearMap.map_add₂, hp, hr]⟩
      | mk u m v =>
        obtain ⟨t, rfl⟩ : ∃ t, app g.iso.invIso.inv t = w :=
          ⟨app g.iso.invIso.hom w, app_inv_app_hom g.iso.invIso w⟩
        obtain ⟨w₀, rfl⟩ : ∃ w₀, app f.iso.invIso.hom w₀ = t :=
          ⟨app f.iso.invIso.inv t, app_hom_app_inv f.iso.invIso t⟩
        induction w₀ using transferMkInv_induction with
        | zero => exact fun q => ⟨0, by simp⟩
        | add w w' hw hw' =>
          intro q
          obtain ⟨p, hp⟩ := hw q
          obtain ⟨r, hr⟩ := hw' q
          exact ⟨p + r, by simp only [map_add, LinearMap.add_apply, hp, hr]⟩
        | mk y n x =>
          intro q
          rw [← hφ, app_inv_app_hom, counitPairing_transferContext, LinearEquiv.symm_apply_apply,
            pairing_assoc, ← app_ract]
          exact ⟨_, rfl⟩
  obtain ⟨p, hp⟩ := hb (opLin B 1) p'
  exact ⟨p, by rwa [LinearEquiv.symm_apply_apply, lact_one] at hp⟩

/-- A compatible map is the map of exactly one 2-morphism. -/
theorem IsInvCompatible.existsUnique_hom₂ (hφ : IsInvCompatible φ) :
    ∃! α : Hom₂ f g, α.iso.homIso.hom = φ := by
  obtain ⟨α, hα⟩ := exists_equivalenceIso_of_bijective φ ⟨hφ.injective, hφ.surjective⟩
  refine ⟨⟨α, equivalenceIso_ext_inv fun z => ?_⟩, hα, fun β hβ =>
      Hom₂.ext_homIso (hβ.trans hα.symm)⟩
  induction z using transferMkInv_induction with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add z z' hz hz' =>
    exact (map_add _ z z').trans ((congrArg₂ (· + ·) hz hz').trans (map_add _ z z').symm)
  | mk y n x =>
    rw [app_trans_invIso, app_transferCongr_invIso, hα]
    exact hφ y n x

end Canon.StellarHom
