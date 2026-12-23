/-
Sections of a bordered surface over its capped group.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Doubled
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.DoubledCapped

/-!
# Sections over the capped surface

The group of a bordered surface with a handle is free on the handles and all circles but one, and
the last circle is the inverse of the product of the commutators and the other circles.  So over
the capped surface group it has sections with any values on all circles.

## Main results

* `Manifold3.CyclicSurgery.Tower.hasSections_capAll`

This file contains lemmas and auxiliary definitions only.
-/

open Function Monoid Surface Port.SurfaceWord

namespace Manifold3.CyclicSurgery.Tower

/-- **Sections with any values on all circles.** -/
theorem hasSections_capAll {g m : ℕ} (hg : 1 ≤ g) :
    HasSections (capAll g m) (peripheralWord g m) := by
  intro E V _ _ π ι hπ hι hker hconj r hr
  let ξ : Coprod (FreeGroup (Fin g × Fin 2)) (FreeGroup (Fin m)) →*
      FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) :=
    Coprod.lift (handleHom g m) (FreeGroup.map Sum.inr)
  let ζ : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →*
      Coprod (FreeGroup (Fin g × Fin 2)) (FreeGroup (Fin m)) :=
    FreeGroup.lift (Sum.elim (fun a => Coprod.inl (FreeGroup.of (handlePair g a)))
      fun j => Coprod.inr (FreeGroup.of j))
  have hζξ : ∀ x, ζ (ξ x) = x := DFunLike.congr_fun (show ζ.comp ξ = MonoidHom.id _ from
    Coprod.hom_ext (FreeGroup.ext_hom _ _ fun a => by simp [ζ, ξ, handleHom])
      (FreeGroup.ext_hom _ _ fun a => by simp [ζ, ξ]))
  have hξζ : ∀ x, ξ (ζ x) = x := DFunLike.congr_fun (show ξ.comp ζ = MonoidHom.id _ from
    FreeGroup.ext_hom _ _ fun a => by rcases a with a | a <;> simp [ζ, ξ, handleHom])
  let cap := (PresentedGroup.mk {orientableWord g}).comp
    (Coprod.lift (MonoidHom.id _) (1 : FreeGroup (Fin m) →* FreeGroup (Fin g × Fin 2)))
  have hcap : ∀ x, cap (ζ x) = capAll g m x := DFunLike.congr_fun (show cap.comp ζ = capAll g m from
    FreeGroup.ext_hom _ _ fun a => by
      rcases a with a | a
      · simp [cap, ζ, capAll, PresentedGroup.of]
      · simp [cap, ζ, capAll])
  obtain ⟨s, hs, hsr⟩ := hasSections_cappedLetters
    (θC := PresentedGroup.mk {orientableWord g}) (PresentedGroup.mk_surjective _)
    (by ext x; exact PresentedGroup.mk_eq_one_iff) hg (Fin m) E V (ζ.comp π) ι
    (fun x => by
      obtain ⟨a, ha⟩ := hπ (ξ x)
      exact ⟨a, by rw [MonoidHom.comp_apply, ha, hζξ]⟩)
    hι (by rw [← MonoidHom.comap_ker, (MonoidHom.ker_eq_bot_iff ζ).2 (LeftInverse.injective hξζ),
      MonoidHom.comap_bot, hker])
    (fun x f => by
      rw [hconj]
      exact congrArg ι (congrArg Multiplicative.ofAdd (funext fun t =>
        congrArg f (congrArg (·⁻¹ * t) (hcap (π x)).symm))))
    (fun o => o.elim ((r (Fin.last m))⁻¹ * ((List.ofFn fun j : Fin m => r j.castSucc).prod)⁻¹)
      fun j => r j.castSucc)
    (by
      rintro (_ | j)
      · have hW : ζ (FreeGroup.map Sum.inl (surfaceRelator g)) = Coprod.inl (orientableWord g) := by
          rw [← handleHom_orientableWord (m := m),
            show handleHom g m (orientableWord g) = ξ (Coprod.inl (orientableWord g)) by simp [ξ],
            hζξ]
        simp only [Option.elim_none, MonoidHom.comp_apply, map_mul, map_inv,
          peripheralWord_last, inv_inv, map_list_prod, List.map_ofFn, Function.comp_def, hr,
          peripheralWord_castSucc]
        rw [mul_inv_cancel_right, hW]
      · simp [hr, ζ])
  refine ⟨s.comp ζ, MonoidHom.ext fun x => ?_, fun k => ?_⟩
  · show π (s (ζ x)) = x
    refine LeftInverse.injective hξζ ?_
    exact DFunLike.congr_fun hs (ζ x)
  · induction k using Fin.lastCases with
    | cast j =>
      have h := hsr (some j)
      simp only [Option.elim_some] at h
      simp [ζ, h]
    | last =>
      have h := hsr none
      have hs' : ∀ j, s (Coprod.inr (FreeGroup.of j)) = r j.castSucc := fun j => hsr (some j)
      simp only [Option.elim_none] at h
      have hW : ζ (FreeGroup.map Sum.inl (surfaceRelator g)) = Coprod.inl (orientableWord g) := by
        rw [← handleHom_orientableWord (m := m),
          show handleHom g m (orientableWord g) = ξ (Coprod.inl (orientableWord g)) by simp [ξ],
          hζξ]
      rw [MonoidHom.comp_apply, peripheralWord_last, map_inv, map_inv, map_mul, map_mul, hW, h,
        map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      simp [Function.comp_def, ζ, hs']

end Manifold3.CyclicSurgery.Tower
