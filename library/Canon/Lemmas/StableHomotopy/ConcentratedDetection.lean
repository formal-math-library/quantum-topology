import Canon.AlgebraicTopology.StableHomotopy.AndersonDual
import Canon.Lemmas.StableHomotopy.CharacterSequence
import Canon.Lemmas.StableHomotopy.CharacterShift
import Canon.Lemmas.StableHomotopy.Fractions
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrpAdditive
import Canon.Lemmas.StableHomotopy.IntegerShift

/-!
# Classes into a shift of `Hℂ` are detected on one homotopy group

A spectrum whose homotopy is `ℂ` in one degree `d` is isomorphic to `Σᵈ Hℂ`, the `d`-fold
suspension of a spectrum that represents the homomorphisms from `π_0` to `ℂ`; so a class of maps
into it is zero as soon as it is trivial on `π_d`.

## Main statements

* `SequentialSpectrum.eq_zero_of_homotopyGroupMap_eq_one`: the detection.
-/

universe u

open CategoryTheory

noncomputable section

namespace SequentialSpectrum

variable {H C : SequentialSpectrum.{u}} {θ : H.homotopyGroup 0 →* Multiplicative ℂ}

/-- For a spectrum `H` that is `Hℂ` under both of its descriptions, a spectrum `C` with homotopy
`ℂ` in degree `d` and no other is `Σᵈ H`. -/
theorem exists_isIso_iterate_suspension (hH : H.IsEilenbergMacLane θ)
    (hR : H.RepresentsCharacters θ) (d : ℕ)
    (hC : ∀ k : ℤ, k ≠ d → Subsingleton (C.homotopyGroup k))
    (ι : C.homotopyGroup (d : ℤ) →* Multiplicative ℂ) (hι : Function.Bijective ι) :
    ∃ (w : HomotopyClasses C (suspension^[d] H))
      (ε : (suspension^[d] H).homotopyGroup (d : ℤ) →* Multiplicative ℂ), IsIso w ∧
        ∀ B : SequentialSpectrum.{u}, Function.Bijective fun g :
            HomotopyClasses B (suspension^[d] H) =>
          ε.comp ((hoHomotopyGroupCommGrp (d : ℤ)).map g).hom := by
  obtain ⟨e, he⟩ := exists_mulEquiv_iterate_suspension
    (fun _ k F κ => ∀ B : SequentialSpectrum.{u}, Function.Bijective fun g : HomotopyClasses B F =>
      κ.comp ((hoHomotopyGroupCommGrp k).map g).hom)
    (fun _ k F κ h => bijective_character_suspension F k κ h)
    d H 0 0 θ hR d d (by simp) (by simp)
  have hε : Function.Bijective (θ.comp e.toMonoidHom) := hH.1.comp e.bijective
  obtain ⟨w, hw⟩ := (he C).2 ι
  obtain ⟨ρ, rfl⟩ := Roof.exists_toHom_eq w
  have hfwd : weakEquivalences ρ.fwd := fun n => by
    by_cases hn : n = d
    · subst hn
      refine (Function.Bijective.of_comp_iff' hε _).1 ?_
      convert hι.comp (ρ.back_mem (d : ℤ)) using 1
      funext a
      refine Eq.trans (congrArg (θ.comp e.toMonoidHom) ?_)
        (DFunLike.congr_fun hw (ρ.back.homotopyGroupMap d a))
      exact (congrArg (fun φ : HomotopyClasses ρ.apex (suspension^[d] H) =>
        ((hoHomotopyGroupCommGrp (d : ℤ)).map φ).hom a) ρ.map_back_comp_toHom).symm.trans
          (map_comp_hom_apply (F := hoHomotopyGroupCommGrp (d : ℤ))
            (toHomotopyCategory.map ρ.back) ρ.toHom a)
    · have := hC n hn
      have : Subsingleton (ρ.apex.homotopyGroup n) := (ρ.back_mem n).1.subsingleton
      have : Subsingleton (H.homotopyGroup (n - d)) := hH.2 _ (sub_ne_zero.2 hn)
      obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_iterate_suspension H d (n - d)
      rw [sub_add_cancel] at c
      have : Subsingleton ((suspension^[d] H).homotopyGroup n) := c.injective.subsingleton
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩
  refine ⟨ρ.toHom, θ.comp e.toMonoidHom, ?_, he⟩
  have : IsIso (toHomotopyCategory.map ρ.back) := weakEquivalences.Q_inverts _ ρ.back_mem
  have : IsIso (toHomotopyCategory.map ρ.fwd) := weakEquivalences.Q_inverts _ hfwd
  have h : ρ.toHom = inv (toHomotopyCategory.map ρ.back) ≫ toHomotopyCategory.map ρ.fwd :=
    (Roof.toHom_eq_iff _ _).2 (IsIso.hom_inv_id_assoc _ _).symm
  rw [h]
  infer_instance

/-- A class of maps into a spectrum with homotopy `ℂ` in degree `d` and no other is zero as soon
as it is trivial on `π_d`. -/
theorem eq_zero_of_homotopyGroupMap_eq_one {J : SequentialSpectrum.{u}} (hJ : J.IsAndersonDual 0)
    (d : ℕ) (hC : ∀ k : ℤ, k ≠ d → Subsingleton (C.homotopyGroup k))
    (ι : C.homotopyGroup (d : ℤ) →* Multiplicative ℂ) (hι : Function.Bijective ι)
    {B : SequentialSpectrum.{u}} (g : HomotopyClasses B C)
    (hg : ∀ b, ((hoHomotopyGroupCommGrp (d : ℤ)).map g).hom b = 1) : g = 0 := by
  obtain ⟨H, -, θ, -, -, hH, hR, -⟩ := hJ
  obtain ⟨w, ε, hw, hε⟩ := exists_isIso_iterate_suspension hH hR d hC ι hι
  have h : g ≫ w = 0 := by
    refine (hε B).1 (MonoidHom.ext fun b => congrArg ε ?_)
    refine Eq.trans ?_ (hoHomotopyGroupCommGrp_map_zero (toHomotopyCategory.obj B)
      (toHomotopyCategory.obj (suspension^[d] H)) (d : ℤ) b).symm
    exact (map_comp_hom_apply (F := hoHomotopyGroupCommGrp (d : ℤ)) g w b).trans
      ((congrArg _ (hg b)).trans (map_one _))
  exact (cancel_mono w).1 (h.trans Limits.zero_comp.symm)

end SequentialSpectrum
